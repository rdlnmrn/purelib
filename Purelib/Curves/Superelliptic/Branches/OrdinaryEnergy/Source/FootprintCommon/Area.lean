module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Source.FootprintCommon.Remainder

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # One positive coordinate area from the retained original probe radius and Horner ceilings -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes
namespace Refinement.Coordinates

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Integration.InverseModel
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget
open Mesh.Coordinates (ProbeQueries firstRow)

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {depth : Nat} {coarse : Refinement cells depth} {coordinates : Coordinates coarse}
  {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {sources : InverseSources cells savedPolynomial constants ceiling} {current start : Nat}
  {models : LeafModels coordinates sources current start} {tolerance : Rational}

namespace LeafRefinements

/-- The original probe radius floor, common Horner ceiling and paid coordinate area. -/
@[expose] public def ProbeAreaFloor (paid : LeafRefinements models tolerance) (cell : Fin faces.regulars.length)
    {probes : ProbeQueries (coarse.mesh cell) (coordinates.get cell) curve.differentialDimension}
    {cap : Rational} (footprints : probes.Footprints cap) (epsilon : Rational) : Type :=
  (radius : {radius : Rational // 0 < radius ∧
    ∀ probe sheet, radius ≤ ((footprints.get probe).get sheet).1.val}) ×
    (remainder : paid.ProbeRemainder cell footprints) ×
    {area : Rational // area = ProbeQueries.Footprints.commonArea radius.val remainder.val epsilon ∧ 0 < area}

/-- Pay a positive original coordinate area before selecting a particular normalized coefficient vector or probe. -/
public def prepareProbeAreaFloor (paid : LeafRefinements models tolerance) (cell : Fin faces.regulars.length)
    {probes : ProbeQueries (coarse.mesh cell) (coordinates.get cell) curve.differentialDimension}
    {cap : Rational} (footprints : probes.Footprints cap) (epsilon : Rational) (positive : 0 < epsilon) :
    paid.ProbeAreaFloor cell footprints epsilon :=
  let radius := footprints.prepareCommonRadius
  let remainder := paid.prepareProbeRemainder cell footprints
  let area := ProbeQueries.Footprints.commonArea radius.val remainder.val epsilon
  ⟨radius, remainder, area, rfl,
    ProbeQueries.Footprints.commonArea_positive radius.property.1 remainder.property.1 positive⟩

end LeafRefinements
end Refinement.Coordinates
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes
