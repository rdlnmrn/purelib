module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Source.Refinement
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Payment
import Purelib.Curves.Superelliptic.Branches.MeshCoords.Faces

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # The ordinary primitive bank on the exact mesh chosen by the paid source family -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.InverseSources

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Integration.InverseModel
open Purelib.Roots
open Refinement.Coordinates

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {sources : InverseSources cells savedPolynomial constants ceiling}
  {requested : Rational} {floor initialDepth : Nat}

namespace EnergyPayments

/-- Actual fine rows, inverse Models and paid primitives at the one retained ordinary source request.

The mesh keeps the original coarse fibres and ordered side refinements.
The fine Model bank is tied to the original coordinate and inverse-source
builders. Each primitive uses the single retained common Model stage.
-/
public structure FinePrimitives (paid : EnergyPayments rows sources requested floor)
    (source : Refinement cells initialDepth) (tolerance : Rational) (current start : Nat) where
  /-- The retained fine mesh with its coarse-fibre retention and side-refinement certificates. -/
  refined : {value : Refinement cells (paid.refinementDepth initialDepth) //
    Refinement.Retains source value ∧ Refinement.RefinesSides source value}
  /-- The retained fine coordinate bank over the refined mesh. -/
  coordinates : Refinement.Coordinates refined.val
  /-- The retained leaf model bank with its identity to `prepareLeafModels`. -/
  modelsData : {value : LeafModels coordinates sources current start //
    value = prepareLeafModels degree cells (paid.refinementDepth initialDepth) refined.val coordinates sources
      (paid.inverse_depth_le initialDepth) current start}
  /-- The retained leaf refinement payments at the common tolerance. -/
  payments : LeafRefinements
    (prepareLeafModels degree cells (paid.refinementDepth initialDepth) refined.val coordinates sources
      (paid.inverse_depth_le initialDepth) current start) tolerance
  /-- The retained ordinary leaf primitive bank at the paid common stage. -/
  primitives : LeafPrimitives rows
    (prepareLeafModels degree cells (paid.refinementDepth initialDepth) refined.val coordinates sources
      (paid.inverse_depth_le initialDepth) current start) payments.stage

/-- Refine the original paid rows and construct the complete ordinary bank at the supplied common tolerance.

The spatial and source-loss maximum is already retained by the supplied
payment. It produces one actual refined mesh and coordinate bank; the
original paid primitive builder uses the Models of those same rows.
-/
public def prepareFinePrimitives (rows : curve.RowPolynomials coefficients)
    (sources : InverseSources cells savedPolynomial constants ceiling)
    (paid : EnergyPayments rows sources requested floor) (source : Refinement cells initialDepth)
    (ambient : Box) (ambient_eq : ambient = bank.ambient)
    (tolerance : Rational) (positive : 0 < tolerance) (current start : Nat) :
    paid.FinePrimitives source tolerance current start :=
  let refined := paid.refine source ambient ambient_eq
  let coordinates := refined.val.prepareCoordinates
  let models := prepareLeafModels degree cells (paid.refinementDepth initialDepth) refined.val coordinates sources
    (paid.inverse_depth_le initialDepth) current start
  let primitives := preparePaidLeafPrimitives rows models tolerance positive
  ⟨refined, coordinates, ⟨models, rfl⟩, primitives.1, primitives.2⟩

end EnergyPayments
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.InverseSources
