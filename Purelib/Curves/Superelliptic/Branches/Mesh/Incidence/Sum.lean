module

public import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Family

/-! # The complete ordinary incidence sum in its original cell order -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.RootIsolation.Power.Frame.Preparation

variable {chosenDepth : Nat}

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes

variable {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_cast sumFin_congr sumFin_family)

namespace Incidence

variable {meshes : identified.Meshes}

set_option cleanup.letToHave false in
/-- Grouping the actual assembled family by cell preserves every original bounded face occurrence once. -/
public theorem sum_by_cell {Value : Type*} [CommRing Value]
    (assembly : Incidence meshes) (value : Fin assembly.count → Value) :
    sumFin value = sumFin (fun cell : Fin faces.regulars.length =>
      sumFin (fun index => value (assembly.encode cell index))) := by
  let count := faces.regulars.length
  let sizes := sizeAt assembly.sizes
  let localValue (cell : Fin count) (index : Fin (sizes cell.val)) :=
    value (assembly.encode cell (Fin.cast (assembly.sizes_eq cell) index))
  have read (index : Fin (Fin.Family.total count sizes)) : value (Fin.cast assembly.count_eq.symm index) =
      localValue (Fin.Family.decode count sizes index).1 (Fin.Family.decode count sizes index).2 := by
    let owner := Fin.Family.decode count sizes index
    have native : Fin.cast (assembly.sizes_eq owner.1).symm (Fin.cast (assembly.sizes_eq owner.1) owner.2) =
        owner.2 := Fin.ext rfl
    have encoded := (congrArg (fun index => Fin.Family.encode count sizes ⟨owner.1, index⟩) native).trans
      (Fin.Family.encode_decode count sizes index)
    exact (congrArg (fun index => value (Fin.cast assembly.count_eq.symm index)) encoded).symm
  calc
    sumFin value = sumFin (fun index => value (Fin.cast assembly.count_eq.symm index)) :=
      (sumFin_cast assembly.count_eq.symm value).symm
    _ = sumFin (fun index => localValue (Fin.Family.decode count sizes index).1
          (Fin.Family.decode count sizes index).2) := sumFin_congr read
    _ = sumFin (fun cell => sumFin (localValue cell)) := sumFin_family count sizes localValue
    _ = _ := sumFin_congr fun cell => sumFin_cast (assembly.sizes_eq cell)
      (fun index => value (assembly.encode cell index))

end Incidence
end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
