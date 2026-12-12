module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners.Bilinear.Family
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.Energy.Source
import Purelib.Data.List.Rat.Order
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Prepare an original ordinary paired-area depth from its fixed source bank -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Geometry.Rational (Box)
open Purelib.Integration.InverseModel
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget
open Curve.RowPolynomials (BoundaryPrimitive)

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {firstCoefficients lastCoefficients : GaussianVector curve.differentialDimension}
  {firstRows : curve.RowPolynomials firstCoefficients} {lastRows : curve.RowPolynomials lastCoefficients}

namespace InverseSources

/-- The mixed value and Taylor ceiling of both rows over the original source cell.

The original ambient and half-clearance determine the shared inverse
forcing ceiling once. Both rows consume those retained inverse bounds.
-/
@[expose] public def pairedCeilingsAt (sources : InverseSources cells savedPolynomial constants ceiling)
    (first : curve.RowPolynomials firstCoefficients) (last : curve.RowPolynomials lastCoefficients)
    (cell : Fin faces.regulars.length) : Rational × Rational :=
  let source := (sources.get cell).2.1
  let inverse := BoundaryPrimitive.sourceInverseCeilings curve source.ambient source.half
  let a := BoundaryPrimitive.ceilingsOn first source.ambient inverse
  let b := BoundaryPrimitive.ceilingsOn last source.ambient inverse
  ⟨max a.1 b.1, 4 * max a.2 b.2⟩

/-- Compute a common pair of ceilings from the original bounded list of regular cells. -/
public def pairedCeilings (sources : InverseSources cells savedPolynomial constants ceiling)
    (first : curve.RowPolynomials firstCoefficients) (last : curve.RowPolynomials lastCoefficients) :
    Rational × Rational :=
  let entries := List.ofFn (sources.pairedCeilingsAt first last)
  ⟨Data.List.Rat.maximum 0 (entries.map Prod.fst), Data.List.Rat.maximum 0 (entries.map Prod.snd)⟩

/-- Both ceilings of an original source cell fit below the corresponding finite common ceilings. -/
public theorem pairedCeilingsAt_le (sources : InverseSources cells savedPolynomial constants ceiling)
    (first : curve.RowPolynomials firstCoefficients) (last : curve.RowPolynomials lastCoefficients)
    (cell : Fin faces.regulars.length) :
    let localBounds := sources.pairedCeilingsAt first last cell
    let common := sources.pairedCeilings first last
    localBounds.1 ≤ common.1 ∧ localBounds.2 ≤ common.2 := by
  let entries := List.ofFn (sources.pairedCeilingsAt first last)
  have member : sources.pairedCeilingsAt first last cell ∈ entries :=
    Data.List.OfFn.Basic.mem_ofFn.mpr ⟨cell, rfl⟩
  have firstMember : (sources.pairedCeilingsAt first last cell).1 ∈ entries.map Prod.fst :=
    Data.List.Map.mem_map_of_mem member
  have lastMember : (sources.pairedCeilingsAt first last cell).2 ∈ entries.map Prod.snd :=
    Data.List.Map.mem_map_of_mem member
  exact ⟨Data.List.Rat.le_maximum_of_mem 0 firstMember, Data.List.Rat.le_maximum_of_mem 0 lastMember⟩

/-- Retain the actual original paired source ceilings and the common finite spatial payment.

The exact original ambient and clearance bounds determine both scalars
before constructing any refined leaves or evaluating either primitive.
-/
public abbrev PairedAreaPreparation (sources : InverseSources cells savedPolynomial constants ceiling)
    (first : curve.RowPolynomials firstCoefficients) (last : curve.RowPolynomials lastCoefficients)
    (target : Rational) (floor : Nat) :=
  (limits : {value : Rational × Rational // value = sources.pairedCeilings first last}) ×
    faces.PairedAreaPayments degree limits.val.1 limits.val.2 target floor

namespace PairedAreaPreparation

/-- Compute the fixed source ceilings and use those same cached values for the single common depth. -/
public def build (sources : InverseSources cells savedPolynomial constants ceiling)
    (first : curve.RowPolynomials firstCoefficients) (last : curve.RowPolynomials lastCoefficients)
    (target : Rational) (positive : 0 < target) (floor : Nat) : sources.PairedAreaPreparation first last target floor :=
  let ceilings := sources.pairedCeilings first last
  ⟨⟨ceilings, rfl⟩, PuncturedFaces.PairedAreaPayments.build faces degree ceilings.1 ceilings.2 target floor positive⟩

end PairedAreaPreparation
end InverseSources
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes
