module

public import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
public import Purelib.Data.Fin.Family.Prefix
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Fin

/-! A shared original vertex-program bank extends by retained paired image
families. The same original programs and image entries remain the values
of the consecutive shared and inner labels; only bounded dispatch occurs. -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.RootIsolation
open Purelib.Polynomial
open Purelib.Data.Fin (addCases addCases_left addCases_right)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

variable {chosenDepth sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}

namespace PuncturedFaces.CellMeshes.Refinement.VertexBank

/-- Extend the same shared vertex programs by the supplied original paired-image families.

The actual total and original family sizes are retained before dispatch.
A shared label uses its exact coordinate and same cached root program.
An inner label decodes its original family once and reads that same image;
no point, root program or finite image table is prepared again.
-/
def extendImages (refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth)
    (vertices : VertexBank refined) (count : Nat) (sizes : Nat → Nat)
    (total : Nat) (total_eq : total = Fin.Family.total count sizes)
    (inner : (family : Fin count) → Fin (sizes family.val) → CoherentNamed × CoherentNamed) :
    Fin (vertices.count + total) → CoherentNamed × CoherentNamed :=
  let sharedCount := vertices.count
  let readShared := fun index : Fin sharedCount =>
    (CoherentNamed.Coherence.exact (vertices.coordinate index), vertices.value index)
  let readInner := fun index : Fin total =>
    let original := Fin.Family.decode count sizes (Fin.cast total_eq index)
    inner original.1 original.2
  addCases readShared readInner

/-- A shared label retains the same exact coordinate name and original cached root program. -/
theorem extendImages_shared (refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth)
    (vertices : VertexBank refined) (count : Nat) (sizes : Nat → Nat)
    (total : Nat) (total_eq : total = Fin.Family.total count sizes)
    (inner : (family : Fin count) → Fin (sizes family.val) → CoherentNamed × CoherentNamed)
    (index : Fin vertices.count) :
    extendImages refined vertices count sizes total total_eq inner (Fin.castAdd total index) =
      (CoherentNamed.Coherence.exact (vertices.coordinate index), vertices.value index) := by
  unfold extendImages
  exact addCases_left _ _ index

/-- An encoded inner label reads the identical original image at its same family and local index. -/
theorem extendImages_inner (refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth)
    (vertices : VertexBank refined) (count : Nat) (sizes : Nat → Nat)
    (total : Nat) (total_eq : total = Fin.Family.total count sizes)
    (inner : (family : Fin count) → Fin (sizes family.val) → CoherentNamed × CoherentNamed)
    (family : Fin count) (index : Fin (sizes family.val)) :
    extendImages refined vertices count sizes total total_eq inner
        (Fin.natAdd vertices.count (Fin.cast total_eq.symm (Fin.Family.encode count sizes ⟨family, index⟩))) =
      inner family index := by
  unfold extendImages
  apply (addCases_right _ _ _).trans
  have restored : Fin.cast total_eq
      (Fin.cast total_eq.symm (Fin.Family.encode count sizes ⟨family, index⟩)) =
        Fin.Family.encode count sizes ⟨family, index⟩ := Fin.ext rfl
  exact congrArg (fun original : Fin.Family.Coordinate count sizes => inner original.1 original.2)
    ((congrArg (Fin.Family.decode count sizes) restored).trans
      (Fin.Family.decode_encode count sizes ⟨family, index⟩))

/-- The original family lift keeps each shared coordinate and program through both exact count casts. -/
theorem extendImages_lift_shared (refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth)
    (vertices : VertexBank refined) (count : Nat) (sizes : Nat → Nat)
    (total : Nat) (total_eq : total = Fin.Family.total count sizes)
    (inner : (family : Fin count) → Fin (sizes family.val) → CoherentNamed × CoherentNamed)
    (family : Fin count) (localCount : Nat) (local_eq : localCount = sizes family.val)
    (index : Fin vertices.count) :
    extendImages refined vertices count sizes total total_eq inner
        (Fin.cast (congrArg (Nat.add vertices.count) total_eq.symm)
          (Fin.Family.lift vertices.count count sizes family
            (Fin.cast (congrArg (Nat.add vertices.count) local_eq) (Fin.castAdd localCount index)))) =
      (CoherentNamed.Coherence.exact (vertices.coordinate index), vertices.value index) := by
  have localRead :
      Fin.cast (congrArg (Nat.add vertices.count) local_eq) (Fin.castAdd localCount index) =
        Fin.castAdd (sizes family.val) index := Fin.ext rfl
  have shared := (congrArg (Fin.Family.lift vertices.count count sizes family) localRead).trans
    (Fin.Family.lift_shared vertices.count count sizes family index)
  have totalRead :
      Fin.cast (congrArg (Nat.add vertices.count) total_eq.symm)
        (Fin.castAdd (Fin.Family.total count sizes) index) = Fin.castAdd total index := Fin.ext rfl
  have reading := (congrArg (Fin.cast (congrArg (Nat.add vertices.count) total_eq.symm)) shared).trans totalRead
  exact (congrArg (extendImages refined vertices count sizes total total_eq inner) reading).trans
    (extendImages_shared refined vertices count sizes total total_eq inner index)

/-- The original family lift reads the same local inner image through both exact count casts. -/
theorem extendImages_lift_inner (refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth)
    (vertices : VertexBank refined) (count : Nat) (sizes : Nat → Nat)
    (total : Nat) (total_eq : total = Fin.Family.total count sizes)
    (inner : (family : Fin count) → Fin (sizes family.val) → CoherentNamed × CoherentNamed)
    (family : Fin count) (localCount : Nat) (local_eq : localCount = sizes family.val)
    (index : Fin localCount) :
    extendImages refined vertices count sizes total total_eq inner
        (Fin.cast (congrArg (Nat.add vertices.count) total_eq.symm)
          (Fin.Family.lift vertices.count count sizes family
            (Fin.cast (congrArg (Nat.add vertices.count) local_eq) (Fin.natAdd vertices.count index)))) =
      inner family (Fin.cast local_eq index) := by
  have localRead :
      Fin.cast (congrArg (Nat.add vertices.count) local_eq) (Fin.natAdd vertices.count index) =
        Fin.natAdd vertices.count (Fin.cast local_eq index) := Fin.ext rfl
  have shifted := (congrArg (Fin.Family.lift vertices.count count sizes family) localRead).trans
    (Fin.Family.lift_inner vertices.count count sizes family (Fin.cast local_eq index))
  have totalRead :
      Fin.cast (congrArg (Nat.add vertices.count) total_eq.symm)
        (Fin.natAdd vertices.count (Fin.Family.encode count sizes ⟨family, Fin.cast local_eq index⟩)) =
      Fin.natAdd vertices.count
        (Fin.cast total_eq.symm (Fin.Family.encode count sizes ⟨family, Fin.cast local_eq index⟩)) := Fin.ext rfl
  have reading := (congrArg (Fin.cast (congrArg (Nat.add vertices.count) total_eq.symm)) shifted).trans totalRead
  exact (congrArg (extendImages refined vertices count sizes total total_eq inner) reading).trans
    (extendImages_inner refined vertices count sizes total total_eq inner family (Fin.cast local_eq index))

end PuncturedFaces.CellMeshes.Refinement.VertexBank

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
