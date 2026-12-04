module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.TargetFace.Cut
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.TargetFace.Coverage
public import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Halfspace
import Purelib.Data.Fin.Check

/-! # Exact local refinement of a parallel transfer by the actual target triangle -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.TargetFace

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (TriangleLocation)
open Purelib.Geometry.Surfaces.Triangulation.AffineCut
  (AffineCoordinates CoordinateInspection Coordinates PlaneRestriction level trianglePosition)
open Purelib.Geometry.Triangles.BoxRefinement (HalfspaceClip)
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open SectionVolume (TriangleTransfer)

variable {box : Box} {equation : Sparse Rational 3} {partition : box.Partition} {input : SectionInput box}
  {volume : SectionVolume equation partition} {right : Prepared input equation} {leaf : Fin partition.leaves.length}
  {points : Fin 3 → Fin 3 → Rational} {proper : box.Proper} {direction : Fin 3 → Rational}
  {original : TriangleLocation partition leaf points}
  {saved : TriangleTransfer volume right.sections proper original direction}

/-- Both successful affine-plane cases retain the exact signed row, regardless of convex inclusion. -/
private def hasAffine {corners : Fin 3 → Vector3 Rational} {position : Vector3 Rational} :
    CoordinateInspection corners position → Prop
  | .offPlane _ => False
  | .outside .. | .located _ => True

/-- Decide signed row availability from the original inverse inspection tag. -/
private instance {corners : Fin 3 → Vector3 Rational} {position : Vector3 Rational}
    (reading : CoordinateInspection corners position) : Decidable (hasAffine reading) := by
  cases reading <;> unfold hasAffine <;> infer_instance

/-- Read the original signed row even when one of its original barycentric coefficients is negative. -/
private def affineRow {corners : Fin 3 → Vector3 Rational} {position : Vector3 Rational}
    (reading : CoordinateInspection corners position) (ready : hasAffine reading) :
    AffineCoordinates corners position :=
  match reading with
  | .offPlane _ => ready.elim
  | .outside row _ _ _ => row
  | .located row => ⟨⟨row.val.val, row.val.property.2⟩, row.property⟩

/-- The displayed three target facets, restricted to their actual original source triangle. -/
public abbrev Restrictions (face : TargetFace right saved.targetImage)
    (transverse : right.sections.affineDirectionalSlope saved.targetLeaf saved.target.val.index direction ≠ 0) :=
  PlaneRestriction.Bank (fun facet => face.sourceCutPlane facet transverse) (sourceCorner saved)

set_option genInjectivity false in
/-- A finite local refinement in the actual source parameter triangle.

The target belongs to the original checked parallel transfer. The
signed rows and exact facet restrictions retain that same pair of
geometric owners, including accepted closed boundary contacts.
-/
public structure Clipped (face : TargetFace right saved.targetImage)
    (transverse : right.sections.affineDirectionalSlope saved.targetLeaf saved.target.val.index direction ≠ 0) where
  /-- Exact signed original target coordinates of all three transferred corners. -/
  signed : ∀ corner, AffineCoordinates face.corners (targetCorner saved corner)
  /-- The original target facets read over the actual source triangle. -/
  restrictions : face.Restrictions transverse
  /-- Each constant restriction permits the indicated original source triangle. -/
  constants : ∀ facet, (restrictions.get facet).ConstantAdmitted
  /-- The actual local line cuts and selected original corner slots. -/
  cells : HalfspaceClip (PlaneRestriction.Bank.lines restrictions) TargetFaceRows.reference

set_option genInjectivity false in
/-- The actual local triangle clip or a checked original affine-plane or constant-side exclusion. -/
public inductive ClipOutcome (face : TargetFace right saved.targetImage)
    (transverse : right.sections.affineDirectionalSlope saved.targetLeaf saved.target.val.index direction ≠ 0) where
  /-- The original inverse check proves that there is no signed target row at this corner. -/
  | offPlane (inspection : face.Inspection) (corner : Fin 3)
      (failure : AffineCoordinates face.corners (targetCorner saved corner) → False)
  /-- The recorded original target facet excludes the original source triangle everywhere. -/
  | excluded (restrictions : face.Restrictions transverse) (facet : Fin 3)
      (failure : ¬ (restrictions.get facet).ConstantAdmitted)
  /-- The exact original local refinement and selected clipped cells. -/
  | clipped (saved : face.Clipped transverse)

/-- Clip the actual original source triangle by the three pulled-back facets of its selected target face.

A negative corner coordinate participates in the finite cuts. The
inverse is read from the ordinary original checked corner bank, and
the finite line sequence retains its exact selected leaf occurrences.
-/
public def clip (face : TargetFace right saved.targetImage)
    (transverse : right.sections.affineDirectionalSlope saved.targetLeaf saved.target.val.index direction ≠ 0) :
    face.ClipOutcome transverse := by
  let inspected := face.inspect
  match Check.check (fun corner => hasAffine (inspected.corners.get corner)) with
  | .invalid corner failed =>
    match same : inspected.corners.get corner with
    | .offPlane absent => exact .offPlane inspected corner absent
    | .outside .. | .located _ =>
      rw [same] at failed
      exact (failed True.intro).elim
  | .valid available =>
    let restrictions := PlaneRestriction.Bank.build
      (fun facet => face.sourceCutPlane facet transverse) (sourceCorner saved)
    match PlaneRestriction.Bank.inspect restrictions TargetFaceRows.reference with
    | .excluded facet failure => exact .excluded restrictions facet failure
    | .clipped constants cells =>
      exact .clipped ⟨fun corner => affineRow (inspected.corners.get corner) (available corner),
        restrictions, constants, cells⟩

namespace Clipped

variable {face : TargetFace right saved.targetImage}
  {transverse : right.sections.affineDirectionalSlope saved.targetLeaf saved.target.val.index direction ≠ 0}

/-- Read one exact signed target coordinate row at an arbitrary normalized point of the original transfer.

The returned row interpolates the same three cached signed target
corner rows; the exact spatial readback uses the original transferred
triangle in its original corner order.
-/
public def affineAt (clip : face.Clipped transverse) (weights : Fin 3 → Rational)
    (total : sumFin weights = 1) :
    AffineCoordinates face.corners (trianglePosition (targetCorner saved) weights) := by
  let coefficients := fun slot => sumFin (fun corner => weights corner * (clip.signed corner).val.val slot)
  have normalized : sumFin coefficients = 1 := by
    unfold coefficients
    rw [sumFin_swap]
    refine (sumFin_congr (fun corner => ?_)).trans total
    rw [sumFin_mul_left, (clip.signed corner).val.property, mul_one]
  have reading (read : Vector3 Rational → Rational)
      (select : ∀ corners weights, read (trianglePosition corners weights) =
        sumFin (fun slot => weights slot * read (corners slot))) :
      read (trianglePosition face.corners coefficients) =
        read (trianglePosition (targetCorner saved) weights) := by
    rw [select, select]
    calc
      _ = sumFin (fun slot => sumFin (fun corner =>
          weights corner * ((clip.signed corner).val.val slot * read (face.corners slot)))) := by
        apply sumFin_congr
        intro slot
        unfold coefficients
        rw [← sumFin_mul_right]
        exact sumFin_congr (fun corner => mul_assoc _ _ _)
      _ = sumFin (fun corner => sumFin (fun slot =>
          weights corner * ((clip.signed corner).val.val slot * read (face.corners slot)))) := sumFin_swap _
      _ = _ := by
        apply sumFin_congr
        intro corner
        rw [sumFin_mul_left, ← select, (clip.signed corner).property]
  exact ⟨⟨coefficients, normalized⟩,
    Vector3.ext (reading Vector3.t (fun _ _ => rfl)) (reading Vector3.r (fun _ _ => rfl))
      (reading Vector3.s (fun _ _ => rfl))⟩

/-- The accepted local cells cover precisely the original source points whose actual images enter the target face.

The exact original affine barycentric coordinates of the transferred
point read the pulled-back target facets. Membership in the finitely
cut source chart is therefore equivalent to nonnegativity of that
actual target row, including points and segments on the boundary.
-/
public theorem cover (clip : face.Clipped transverse) (weights : Fin 3 → Rational)
    (nonnegative : ∀ slot, 0 ≤ weights slot) (total : sumFin weights = 1) :
    (∀ facet, 0 ≤ (clip.affineAt weights total).val.val facet) ↔
      ∃ child, (clip.cells.cells.get child).Contains (point (TargetFaceRows.parameter weights)) := by
  have checked := PlaneRestriction.Bank.cover clip.restrictions clip.constants clip.cells weights total
  have read (facet : Fin 3) := face.sourceCut_weight facet transverse weights (clip.affineAt weights total)
  constructor
  · intro inside
    exact checked.mp ⟨TargetFaceRows.reference_contains weights nonnegative total,
      fun facet => (inside facet).trans_eq (read facet).symm⟩
  · intro covered facet
    exact ((checked.mpr covered).2 facet).trans_eq (read facet)

/-- A source point in a retained clipped cell has exact nonnegative coordinates in the original target triangle. -/
public def coordinates (clip : face.Clipped transverse) (weights : Fin 3 → Rational)
    (nonnegative : ∀ slot, 0 ≤ weights slot) (total : sumFin weights = 1)
    (covered : ∃ child, (clip.cells.cells.get child).Contains (point (TargetFaceRows.parameter weights))) :
    Coordinates face.corners (trianglePosition (targetCorner saved) weights) :=
  let row := clip.affineAt weights total
  ⟨⟨row.val.val, (clip.cover weights nonnegative total).mpr covered, row.val.property⟩, row.property⟩

end Clipped

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.TargetFace
