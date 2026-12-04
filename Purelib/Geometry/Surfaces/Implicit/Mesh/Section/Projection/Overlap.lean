module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Projection
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.TargetFace.Incidence.Completeness
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Fin.Check
import Purelib.Data.Rat.Fraction.Order.Basic

/-! # Exact overlap decisions for the open fibers of original section faces -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {proposal : MeshProposal prepared.flat.source}
  {firstFace lastFace : Fin prepared.flat.faceCount} {firstWeights lastWeights : Fin 3 → Rational}

/-- Classify the actual convex parameters of a retained lift in their original triangle. -/
public def faceSupport {face : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
    (lifted : FaceLift prepared face weights) : FaceSupport weights :=
  FaceSupport.inspect weights
    (fun slot => lifted.weights_eq slot ▸ lifted.coordinates.property.1 slot)
    ((sumFin_congr lifted.weights_eq).symm.trans lifted.coordinates.property.2.1)

set_option genInjectivity false in
/-- Overlapping points in distinct original section faces use a common indexed vertex or actual reversed mate.

Both original lifted points keep their own parameter support. The
actual closed mesh provides the vertex or directed-edge identification.
-/
public structure Shared (mesh : SectionMesh proposal)
    (_first : FaceLift prepared firstFace firstWeights) (_last : FaceLift prepared lastFace lastWeights) where
  /-- The original support of the first convex parameter row. -/
  firstSupport : FaceSupport firstWeights
  /-- The original support of the second convex parameter row. -/
  lastSupport : FaceSupport lastWeights
  /-- These supports meet at an original vertex or reversed edge, with its exact clock relation. -/
  compatible : FaceSupport.Compatible mesh firstFace lastFace firstSupport lastSupport

namespace Shared

variable {mesh : SectionMesh proposal} {first : FaceLift prepared firstFace firstWeights}
  {last : FaceLift prepared lastFace lastWeights}

/-- The compatible original supports give the same exact affine point. -/
public theorem linearPosition_eq (saved : Shared mesh first last) :
    prepared.linearPosition firstFace firstWeights = prepared.linearPosition lastFace lastWeights :=
  FaceSupport.linearPosition_eq mesh firstFace lastFace saved.firstSupport saved.lastSupport saved.compatible

/-- All equal-depth finite observations of the common point agree in original spatial coordinates. -/
public theorem sample_eq (saved : Shared mesh first last) (depth : Nat) :
    first.sample depth = last.sample depth :=
  first.sample_eq_of_linearPosition_eq last saved.linearPosition_eq depth

/-- An actual physical coincidence on distinct original faces has a checked incidence owner. -/
public def ofPosition (mesh : SectionMesh proposal)
    (first : FaceLift prepared firstFace firstWeights) (last : FaceLift prepared lastFace lastWeights)
    (distinct : firstFace ≠ lastFace)
    (same : prepared.linearPosition firstFace firstWeights = prepared.linearPosition lastFace lastWeights) :
    Shared mesh first last :=
  let before := first.faceSupport
  let after := last.faceSupport
  ⟨before, after, FaceSupport.compatible_of_distinct_faces mesh first last distinct before after same⟩

/-- Coincident actual interior root samples recover their original shared face support.

The two retained depths may differ, and no residual bound or caller
selection of their common feature is needed.
-/
public def ofInteriorSamples (mesh : SectionMesh proposal) (distinct : firstFace ≠ lastFace)
    {firstDepth lastDepth : Nat} (before : first.CrossingSample firstDepth) (after : last.CrossingSample lastDepth)
    (insideFirst : 0 < before.bracket.interval.lower ∧ before.bracket.interval.lower < 1)
    (insideLast : 0 < after.bracket.interval.lower ∧ after.bracket.interval.lower < 1)
    (same : ∀ axis, before.point axis = after.point axis) : Shared mesh first last :=
  ofPosition mesh first last distinct (before.linearPosition_eq_of_interior_sample after insideFirst insideLast same)

end Shared

set_option genInjectivity false in
/-- Distinct section-face points have checked shared incidence or exactly disjoint open fibers. -/
public inductive Overlap (mesh : SectionMesh proposal)
    (first : FaceLift prepared firstFace firstWeights) (last : FaceLift prepared lastFace lastWeights) where
  /-- The two actual original supports identify one checked mesh point. -/
  | shared (saved : Shared mesh first last)
  /-- This original physical coordinate differs in the two retained affine section positions. -/
  | apart (axis : Fin 3)
      (different : spatialCoordinate (prepared.linearPosition firstFace firstWeights) axis ≠
        spatialCoordinate (prepared.linearPosition lastFace lastWeights) axis)

/-- Distinct original affine coordinates exclude all spatial coincidences at strictly interior clocks. -/
public theorem fiberPosition_ne_of_linearCoordinate_ne
    (first : FaceLift prepared firstFace firstWeights) (last : FaceLift prepared lastFace lastWeights)
    (axis : Fin 3) (different : spatialCoordinate (prepared.linearPosition firstFace firstWeights) axis ≠
      spatialCoordinate (prepared.linearPosition lastFace lastWeights) axis)
    (before after : Rational) (insideFirst : 0 < before ∧ before < 1)
    (insideLast : 0 < after ∧ after < 1) :
    first.fiberPosition before ⟨insideFirst.1.le, insideFirst.2.le⟩ ≠
      last.fiberPosition after ⟨insideLast.1.le, insideLast.2.le⟩ :=
  fun same => different (congrArg (fun position => spatialCoordinate position axis)
    (first.linearPosition_eq_of_interior_fiberPosition last before after insideFirst insideLast same))

/-- Check the exact original mesh support or report a coordinate witnessing disjoint original fibers.

The same checked original polyhedral mesh supplies both cyclic face
owners. The three rational affine coordinate tests provide the actual
decision, regardless of any future root-sampling budgets.
-/
public def inspectOverlap (mesh : SectionMesh proposal)
    (first : FaceLift prepared firstFace firstWeights) (last : FaceLift prepared lastFace lastWeights)
    (distinct : firstFace ≠ lastFace) : Overlap mesh first last := by
  let before := prepared.linearPosition firstFace firstWeights
  let after := prepared.linearPosition lastFace lastWeights
  match Check.check (fun axis : Fin 3 => spatialCoordinate before axis = spatialCoordinate after axis) with
  | .valid same => exact .shared (Shared.ofPosition mesh first last distinct
      (Vector3.ext (same 0) (same 1) (same 2)))
  | .invalid axis different => exact .apart axis different

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift
