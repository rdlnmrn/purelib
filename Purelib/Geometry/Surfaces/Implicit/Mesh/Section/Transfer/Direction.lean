module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.AffineCut.Common.Transfer
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.TriangleProjectionPlane
public import Purelib.LinearAlgebra.Coordinates3.Vector.Rational.Transverse
import Purelib.Data.Fin
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Geometry.Space.Tetrahedron.Fiber.Edge
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Secants

/-! # Transverse directions inherited from original section faces -/

namespace Purelib.Geometry.Surfaces.Implicit

open Purelib.Data.Fin (divNat modNat divNat_mkDivMod modNat_mkDivMod)
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

namespace SectionVolume

variable {box : Box} {partition : box.Partition} {equation : Sparse Rational 3}

/-- The unchanged sampled affine normals in original leaf and tetrahedron order. -/
public def affineNormals (volume : SectionVolume equation partition) : List (Vector3 Rational) :=
  List.ofFn fun row : Fin (partition.leaves.length * 6) =>
    (volume.affineExtensionPlane (divNat row) (modNat row)).normal

/-- The actual original sampled affine normal is in the retained ordered normal list. -/
public theorem affineNormal_mem (volume : SectionVolume equation partition)
    (leaf : Fin partition.leaves.length) (cell : Fin 6) :
    (volume.affineExtensionPlane leaf cell).normal ∈ volume.affineNormals := by
  unfold affineNormals
  refine mem_ofFn.mpr ⟨Fin.mkDivMod leaf cell, ?_⟩
  rw [divNat_mkDivMod, modNat_mkDivMod]

/-- At an original tetrahedron vertex the sampled affine extension reads the corresponding value. -/
private theorem affineExtension_vertex (volume : SectionVolume equation partition) (proper : box.Proper)
    (leaf : Fin partition.leaves.length) (cell : Fin 6) (vertex : Fin 4) :
    volume.affineExtension leaf cell
        (spatialCoordinate ((partition.leaves.get leaf).tetrahedronVertices cell vertex)) =
      ((volume.get leaf).get cell).readings.value vertex := by
  let vertices := (partition.leaves.get leaf).tetrahedronVertices cell
  let point := spatialCoordinate (vertices vertex)
  have write (vector : Vector3 Rational) :
      (⟨spatialCoordinate vector 0, spatialCoordinate vector 1, spatialCoordinate vector 2⟩ : Vector3 Rational) =
        vector := by
    cases vector
    rfl
  let location : (partition.leaves.get leaf).TetrahedronLocation point :=
    ⟨cell, Barycentric.vertex vertex, (Barycentric.vertex_position vertex vertices).trans
      (write (vertices vertex)).symm⟩
  exact (volume.affineExtension_eq_value proper leaf location).trans
    (Barycentric.vertex_affine vertex ((volume.get leaf).get cell).readings.value)

/-- Distinct original vertex readings rule out a constant sampled affine plane. -/
public theorem affineNormal_ne_zero (volume : SectionVolume equation partition) (proper : box.Proper)
    (leaf : Fin partition.leaves.length) (cell : Fin 6) (first last : Fin 4)
    (different : ((volume.get leaf).get cell).readings.value first ≠ ((volume.get leaf).get cell).readings.value last) :
    (volume.affineExtensionPlane leaf cell).normal ≠ (⟨0, 0, 0⟩ : Vector3 Rational) := by
  intro zero
  let ext := volume.affineExtensionPlane leaf cell
  have level (vertex : Fin 4) : ext.constant = ((volume.get leaf).get cell).readings.value vertex := by
    let point := spatialCoordinate ((partition.leaves.get leaf).tetrahedronVertices cell vertex)
    have original := volume.affineExtensionPlane_level leaf cell point
    change ext.normal.dot ⟨point 0, point 1, point 2⟩ + ext.constant =
      volume.affineExtension leaf cell point at original
    change ext.normal = Vector3.zero at zero
    rw [zero, Vector3.dot_zero_left, _root_.zero_add] at original
    exact original.trans (volume.affineExtension_vertex proper leaf cell vertex)
  exact different ((level first).symm.trans (level last))

end SectionVolume

namespace SectionInput.Prepared

variable {box : Box} {input nextInput : SectionInput box} {equation : Sparse Rational 3}

/-- Read the sampled normal of the original tetrahedron of this actual flattened source face. -/
public def originalAffineNormal (prepared : Prepared input equation) (face : Fin prepared.flat.faceCount) :
    Vector3 Rational :=
  let row := (prepared.flat.locate face).1
  (prepared.sections.affineExtensionPlane (divNat row) (modNat row)).normal

/-- The finite direction table protects the source face normal and each actual target plane. -/
public abbrev ProjectionDirections (prepared : Prepared input equation) (next : Prepared nextInput equation) :=
  DependentVector fun face : Fin prepared.flat.faceCount =>
    let base := prepared.originalAffineNormal face
    let normals := base :: next.sections.affineNormals
    { direction : Vector3 Rational //
      Vector3.Rational.TransverseTo normals direction ∧ Vector3.Rational.PreservesSlopeSigns normals base direction }

/-- Prepare directions for actual source faces with one shared target-normal inventory.

Each source face starts along its own original sampled normal. If that
direction is parallel to an original nonconstant target plane, a certified
positive perturbation keeps the sign of every already nonzero source and
target slope. The common perturbation ray is computed once for both meshes.
-/
public def prepareProjectionDirections (prepared : Prepared input equation) (next : Prepared nextInput equation) :
    ProjectionDirections prepared next :=
  let source := prepared.sections.affineNormals
  let target := next.sections.affineNormals
  let ray := Vector3.Rational.transverseDirection (source ++ target)
  DependentVector.ofFn fun face =>
    let base := prepared.originalAffineNormal face
    Vector3.Rational.perturbTransverse (base :: target)
      ⟨ray.val, fun normal member =>
        ray.property normal (by
          rcases Membership.mem_cons.mp member with same | inTarget
          · have fromSource : base ∈ source :=
              prepared.sections.affineNormal_mem (divNat (prepared.flat.locate face).1)
                (modNat (prepared.flat.locate face).1)
            exact same.symm ▸ Membership.mem_append.mpr (Or.inl fromSource)
          · exact Membership.mem_append.mpr (Or.inr inTarget))⟩ base

namespace ProjectionDirections

variable {prepared : Prepared input equation} {next : Prepared nextInput equation}

/-- Read the original-face direction in the coordinate shape used by the inherited transfer sweep. -/
public def direction (saved : ProjectionDirections prepared next) (face : Fin prepared.flat.faceCount) :
    Fin 3 → Rational :=
  spatialCoordinate (saved.get face).val

/-- The sweep's exact directional slope reads the same retained target normal and original-face vector. -/
public theorem slope_eq (saved : ProjectionDirections prepared next)
    (face : Fin prepared.flat.faceCount) (leaf : Fin nextInput.partition.leaves.length) (cell : Fin 6) :
    next.sections.affineDirectionalSlope leaf cell (saved.direction face) =
      (next.sections.affineExtensionPlane leaf cell).normal.dot (saved.get face).val := by
  rw [← next.sections.affineExtensionPlane_slope]
  unfold direction
  cases (saved.get face).val
  rfl

/-- The selected direction projects transversely on every actual nonconstant target sampled plane. -/
public theorem slope_ne_zero (saved : ProjectionDirections prepared next)
    (face : Fin prepared.flat.faceCount) (leaf : Fin nextInput.partition.leaves.length) (cell : Fin 6)
    (nonconstant : (next.sections.affineExtensionPlane leaf cell).normal ≠ (⟨0, 0, 0⟩ : Vector3 Rational)) :
    next.sections.affineDirectionalSlope leaf cell (saved.direction face) ≠ 0 :=
  fun zero => (saved.get face).property.1 _
    (List.mem_cons_of_mem _ (next.sections.affineNormal_mem leaf cell)) nonconstant
    ((saved.slope_eq face leaf cell).symm.trans zero)

/-- Every original mixed-sign target tetrahedron accepts the chosen direction's affine slope. -/
public theorem slope_ne_zero_of_mixed (saved : ProjectionDirections prepared next) (face : Fin prepared.flat.faceCount)
    (leaf : Fin nextInput.partition.leaves.length) (cell : Fin 6)
    {readings : TetrahedronInspection.VertexReadings equation (nextInput.partition.leaves.get leaf) cell}
    {attempt : TetrahedronInspection.MixedAttempt readings}
    (mixed : (next.sections.get leaf).get cell = .mixed readings attempt) :
    next.sections.affineDirectionalSlope leaf cell (saved.direction face) ≠ 0 := by
  apply saved.slope_ne_zero
  apply next.sections.affineNormal_ne_zero next.proper leaf cell attempt.first.val attempt.last.val
  rw [mixed]
  exact ((readings.negative attempt.first.val attempt.first.property (attempt.nonzero _)).trans
    (readings.positive attempt.last.val attempt.last.property)).ne

/-- An exact parallel failure against the selected direction identifies an originally constant affine plane. -/
public theorem normal_eq_zero_of_parallel (saved : ProjectionDirections prepared next)
    (face : Fin prepared.flat.faceCount) (leaf : Fin nextInput.partition.leaves.length) (cell : Fin 6)
    (parallel : next.sections.affineDirectionalSlope leaf cell (saved.direction face) = 0) :
    (next.sections.affineExtensionPlane leaf cell).normal = (⟨0, 0, 0⟩ : Vector3 Rational) := by
  by_cases zero : (next.sections.affineExtensionPlane leaf cell).normal = (⟨0, 0, 0⟩ : Vector3 Rational)
  · exact zero
  · exact (saved.slope_ne_zero face leaf cell zero parallel).elim

/-- The original face normal's two strict target slope signs survive the retained direction choice. -/
public theorem preservesSlopeSigns (saved : ProjectionDirections prepared next)
    (face : Fin prepared.flat.faceCount) (leaf : Fin nextInput.partition.leaves.length) (cell : Fin 6) :
    let normal := (next.sections.affineExtensionPlane leaf cell).normal
    let base := normal.dot (prepared.originalAffineNormal face)
    (0 < base → 0 < next.sections.affineDirectionalSlope leaf cell (saved.direction face)) ∧
      (base < 0 → next.sections.affineDirectionalSlope leaf cell (saved.direction face) < 0) := by
  rw [saved.slope_eq face leaf cell]
  exact (saved.get face).property.2 _ (List.mem_cons_of_mem _ (next.sections.affineNormal_mem leaf cell))

/-- A nonzero original source face normal still has strictly positive slope along its selected direction. -/
public theorem source_slope_positive (saved : ProjectionDirections prepared next)
    (face : Fin prepared.flat.faceCount) (nonconstant : prepared.originalAffineNormal face ≠ ⟨0, 0, 0⟩) :
    let row := (prepared.flat.locate face).1
    0 < prepared.sections.affineDirectionalSlope (divNat row) (modNat row) (saved.direction face) := by
  let base := prepared.originalAffineNormal face
  have stable : 0 < base.dot (saved.get face).val :=
    ((saved.get face).property.2 base List.mem_cons_self).1 (Vector3.Rational.quadrance_pos base nonconstant)
  dsimp only
  rw [← prepared.sections.affineExtensionPlane_slope]
  unfold direction
  have read (point : Vector3 Rational) :
      (⟨spatialCoordinate point 0, spatialCoordinate point 1, spatialCoordinate point 2⟩ : Vector3 Rational) =
        point := by
    cases point
    rfl
  rw [read]
  exact stable

end ProjectionDirections
end SectionInput.Prepared
end Purelib.Geometry.Surfaces.Implicit
