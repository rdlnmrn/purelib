module

public import Purelib.Curves.Superelliptic.Branches.MeshCoords.InverseModel

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Source agreement of the retained coarse and fine inverse leaf models -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Roots

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Power.Grid.FrameBank bank.grid degree} {edges : Power.Grid.EdgeBank frames}
  {cells : faces.CellMeshes edges} {coarseDepth fineDepth : Nat}
  {coarse : PuncturedFaces.CellMeshes.Refinement cells coarseDepth}
  {fine : PuncturedFaces.CellMeshes.Refinement cells fineDepth}
  {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Fraction.Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}

namespace PuncturedFaces.CellMeshes.Refinement.Coordinates

set_option cleanup.letToHave false in
/-- The two prepared leaf models at the same original source retain its ambient box and half-clearance. -/
public theorem prepareLeafModels_source_agreement
    (coarseCoordinates : Coordinates coarse) (fineCoordinates : Coordinates fine)
    (sources : InverseSources cells savedPolynomial constants ceiling)
    (coarseOrdered : sources.depth ≤ coarseDepth) (fineOrdered : sources.depth ≤ fineDepth)
    (coarseCurrent coarseStart fineCurrent fineStart : Nat)
    (index : Fin faces.regulars.length)
    (coarseRow : Fin (coarseCoordinates.get index).count) (fineRow : Fin (fineCoordinates.get index).count)
    (coarseSheet fineSheet : Fin degree.value) :
    let first := prepareLeafModels degree cells coarseDepth coarse coarseCoordinates sources
      coarseOrdered coarseCurrent coarseStart
    let last := prepareLeafModels degree cells fineDepth fine fineCoordinates sources fineOrdered fineCurrent fineStart
    let original := (((first.get index).get coarseRow).get coarseSheet).2.val
    let moved := (((last.get index).get fineRow).get fineSheet).2.val
    moved.source.1.val = original.source.1.val ∧ moved.region.bound = original.region.bound := by
  intro first last original moved
  have a := prepareLeafModels_source_bounds degree cells coarseDepth coarse coarseCoordinates sources
    coarseOrdered coarseCurrent coarseStart index coarseRow coarseSheet
  have b := prepareLeafModels_source_bounds degree cells fineDepth fine fineCoordinates sources
    fineOrdered fineCurrent fineStart index fineRow fineSheet
  exact ⟨b.1.trans a.1.symm, b.2.trans a.2.symm⟩

end PuncturedFaces.CellMeshes.Refinement.Coordinates
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
