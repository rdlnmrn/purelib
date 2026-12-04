module

public import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Central.Restriction
public import Purelib.Geometry.Triangles.BoxRefinement.Halfspaces
import Purelib.Data.Fin.Check
import Purelib.Data.List.FilterMap
import Purelib.Data.List.OfFn.Basic

/-! # Clip an original affine triangle by a finite bank of actual spatial halfspaces -/

namespace Purelib.Geometry.Surfaces.Triangulation.AffineCut

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data
open Purelib.Data.Fin (Check)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List.FilterMap (mem_filterMap)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

namespace PlaneRestriction

variable {plane : Plane3 Rational} {source : Fin 3 → Vector3 Rational}

/-- Read the exact endpoints of the directed nonconstant case. -/
private def directedLine : PlaneRestriction plane source → Option (Canonical × Canonical)
  | .constant .. => none
  | .line first last .. => some (first, last)

/-- A constant restriction is admissible exactly when it is inward everywhere. -/
@[expose] public def ConstantAdmitted : PlaneRestriction plane source → Prop
  | .constant value _ => 0 ≤ value
  | .line .. => True

/-- Decide the actual sign of a constant restriction in its retained branch. -/
public instance (saved : PlaneRestriction plane source) : Decidable saved.ConstantAdmitted :=
  match saved with
  | .constant value _ => inferInstanceAs (Decidable ((0 : Rational) ≤ value))
  | .line .. => isTrue True.intro

/-- Failure of the constant admission means every point is strictly outside the original halfspace. -/
public theorem constant_outside (saved : PlaneRestriction plane source) (rejected : ¬ saved.ConstantAdmitted)
    (query : Canonical) : ¬ 0 ≤ saved.chartLevel query := by
  cases saved with
  | line first last distinct read => exact False.elim (rejected True.intro)
  | constant value read =>
    rw [chartLevel_constant]
    exact rejected

/-- The ordered exact restrictions of the original spatial planes in one original source triangle. -/
public abbrev Bank {count : Nat} (planes : Fin count → Plane3 Rational) (source : Fin 3 → Vector3 Rational) :=
  DependentVector fun facet => PlaneRestriction (planes facet) source

namespace Bank

variable {count : Nat} {planes : Fin count → Plane3 Rational} {source : Fin 3 → Vector3 Rational}

/-- Read each actual spatial halfspace once in the same normalized source chart. -/
public def build (planes : Fin count → Plane3 Rational) (source : Fin 3 → Vector3 Rational) : Bank planes source :=
  DependentVector.ofFn fun facet => PlaneRestriction.build (planes facet) source

/-- Read the actual nonconstant facet lines in their original order. -/
public def lines (restricted : Bank planes source) : List (Canonical × Canonical) :=
  (List.ofFn fun facet : Fin count => facet).filterMap fun facet => (restricted.get facet).directedLine

/-- The ordered inward lines reproduce every original halfspace restriction once constants are accepted. -/
public theorem lines_iff (restricted : Bank planes source)
    (constants : ∀ facet, (restricted.get facet).ConstantAdmitted) (query : Canonical) :
    (∀ edge ∈ lines restricted, 0 ≤ edgeSide edge (point query)) ↔
      ∀ facet, 0 ≤ (restricted.get facet).chartLevel query := by
  constructor
  · intro all facet
    cases saved : restricted.get facet with
    | constant value read =>
      have valid := constants facet
      rw [saved] at valid
      rw [PlaneRestriction.chartLevel_constant]
      exact valid
    | line first last distinct read =>
      have member : (first, last) ∈ lines restricted := mem_filterMap.mpr
        ⟨facet, List.OfFn.Basic.mem_ofFn.mpr ⟨facet, rfl⟩, by rw [saved]; rfl⟩
      have admitted := all (first, last) member
      rw [edgeSide_eq_level] at admitted
      rw [PlaneRestriction.chartLevel_line]
      exact admitted
  · intro all edge member
    obtain ⟨facet, _, read⟩ := mem_filterMap.mp member
    cases saved : restricted.get facet with
    | constant value equality =>
      rw [saved] at read
      cases read
    | line first last distinct equality =>
      rw [saved] at read
      have same : (first, last) = edge := Option.some.inj read
      have inward := all facet
      rw [saved, PlaneRestriction.chartLevel_line] at inward
      rw [← same, edgeSide_eq_level]
      exact inward

set_option genInjectivity false in
/-- The exact local clip of an original chart triangle by its actual spatial halfspaces.

An outward constant records the original obstructing facet. All other
cases retain the original halfspace restrictions and their exact local closed cells.
-/
public inductive Outcome (restricted : Bank planes source) (chart : CoordinateTriangle) where
  /-- The supplied original facet excludes every normalized source row. -/
  | excluded (facet : Fin count) (outside : ¬ (restricted.get facet).ConstantAdmitted)
  /-- Every constant permits the original work recorded in the planar clip. -/
  | clipped (constants : ∀ facet, (restricted.get facet).ConstantAdmitted)
      (cells : HalfspaceClip (lines restricted) chart)

/-- Classify constant obstructions before cutting the one original chart triangle. -/
public def inspect (restricted : Bank planes source) (chart : CoordinateTriangle) : Outcome restricted chart :=
  match Check.check fun facet => (restricted.get facet).ConstantAdmitted with
  | .valid constants => .clipped constants (HalfspaceClip.build (lines restricted) chart)
  | .invalid facet outside => .excluded facet outside

/-- An excluded original constant rules out its own spatial level at every normalized source point. -/
public theorem excluded (restricted : Bank planes source) (facet : Fin count)
    (outside : ¬ (restricted.get facet).ConstantAdmitted) (weights : Fin 3 → Rational)
    (total : sumFin weights = 1) : ¬ 0 ≤ level (planes facet) (trianglePosition source weights) := by
  rw [← (restricted.get facet).chartLevel_eq weights total]
  exact (restricted.get facet).constant_outside outside _

/-- The exact retained local cells cover precisely the normalized source rows in all original halfspaces.

The source-chart membership and the spatial restriction are checked at
one original row. The retained cells include all closed contacts.
-/
public theorem cover (restricted : Bank planes source) {chart : CoordinateTriangle}
    (constants : ∀ facet, (restricted.get facet).ConstantAdmitted)
    (cells : HalfspaceClip (lines restricted) chart) (weights : Fin 3 → Rational) (total : sumFin weights = 1) :
    (FaceContains chart (point ⟨weights 1, weights 2⟩) ∧
      ∀ facet, 0 ≤ level (planes facet) (trianglePosition source weights)) ↔
      ∃ child, (cells.cells.get child).Contains (point ⟨weights 1, weights 2⟩) := by
  have equal (facet : Fin count) := (restricted.get facet).chartLevel_eq weights total
  constructor
  · intro ⟨sourceInside, spatialInside⟩
    exact (cells.cover _).mp ⟨sourceInside, (lines_iff restricted constants _).mpr fun facet =>
      (spatialInside facet).trans_eq (equal facet).symm⟩
  · intro covered
    obtain ⟨sourceInside, linesInside⟩ := (cells.cover _).mpr covered
    exact ⟨sourceInside, fun facet => ((lines_iff restricted constants _).mp linesInside facet).trans_eq (equal facet)⟩

end Bank
end PlaneRestriction
end Purelib.Geometry.Surfaces.Triangulation.AffineCut
