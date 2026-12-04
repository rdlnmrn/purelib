module

public import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Halfspace

/-! # Exact local clipping by the original left-to-right cone facets -/

namespace Purelib.Geometry.Surfaces.Triangulation.AffineCut.Cone

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

variable {center : Vector3 Rational} {target source : Fin 3 → Vector3 Rational} {cone : Cone center target}

/-- Read the actual nonconstant cone facet lines in their original order. -/
public def clipLines (restricted : cone.Restrictions source) : List (Canonical × Canonical) :=
  PlaneRestriction.Bank.lines restricted

/-- The ordered inward lines reproduce every original cone restriction once constants are accepted. -/
public theorem clipLines_iff (restricted : cone.Restrictions source)
    (constants : ∀ facet, (restricted.get facet).ConstantAdmitted) (query : Canonical) :
    (∀ edge ∈ clipLines restricted, 0 ≤ edgeSide edge (point query)) ↔
      ∀ facet, 0 ≤ (restricted.get facet).chartLevel query :=
  PlaneRestriction.Bank.lines_iff restricted constants query

set_option genInjectivity false in
/-- The exact local clip of an original chart triangle by its actual target cone.

An outward constant records the original obstructing facet. All other
cases retain the original cone restrictions and their exact local closed cells.
-/
public inductive ClipOutcome (restricted : cone.Restrictions source) (chart : CoordinateTriangle) where
  /-- The supplied original facet excludes every normalized original source row. -/
  | excluded (facet : Fin 3) (outside : ¬ (restricted.get facet).ConstantAdmitted)
  /-- Every constant permits the original work recorded in the planar clip. -/
  | clipped (constants : ∀ facet, (restricted.get facet).ConstantAdmitted)
      (cells : HalfspaceClip (clipLines restricted) chart)

/-- Classify constant obstructions before cutting the one original chart triangle. -/
public def clip (restricted : cone.Restrictions source) (chart : CoordinateTriangle) : ClipOutcome restricted chart :=
  match PlaneRestriction.Bank.inspect restricted chart with
  | .clipped constants cells => .clipped constants cells
  | .excluded facet outside => .excluded facet outside

/-- A rejected constant rules out actual spatial cone containment of every normalized original source row. -/
public theorem clip_excluded (restricted : cone.Restrictions source) (facet : Fin 3)
    (outside : ¬ (restricted.get facet).ConstantAdmitted) (weights : Fin 3 → Rational) (total : sumFin weights = 1) :
    ¬ cone.Contains (trianglePosition source weights) :=
  fun inside => PlaneRestriction.Bank.excluded restricted facet outside weights total (inside facet)

/-- The local selected-slot cells cover the closed original chart exactly where it enters the spatial cone.

The normalized source row supplies the same chart coordinates and
original spatial point in both directions of the equivalence.
-/
public theorem clip_cover (restricted : cone.Restrictions source) {chart : CoordinateTriangle}
    (constants : ∀ facet, (restricted.get facet).ConstantAdmitted)
    (cells : HalfspaceClip (clipLines restricted) chart) (weights : Fin 3 → Rational) (total : sumFin weights = 1) :
    (FaceContains chart (point ⟨weights 1, weights 2⟩) ∧ cone.Contains (trianglePosition source weights)) ↔
      ∃ child, (cells.cells.get child).Contains (point ⟨weights 1, weights 2⟩) :=
  PlaneRestriction.Bank.cover restricted constants cells weights total

end Purelib.Geometry.Surfaces.Triangulation.AffineCut.Cone
