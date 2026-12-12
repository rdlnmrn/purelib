module

import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners.Refinement
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Payment
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary
public import Purelib.Topology.Surface.DiskClosure.NativePaths.Refinement.Sources

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Paid period stages of the original ordinary source faces -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure.NativePath (ChartSourceFamily)
open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_pos)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)

variable {chosenDepth : Nat} {degree : Nat.Positive.RootDegree}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}

namespace PuncturedFaces.CellMeshes.Refinement.Coordinates.LeafPrimitives

open Exteriors.Sewing.Vertices.Meshes (Incidence)

variable {exteriors : Exteriors refined} {sewing : exteriors.Sewing}
  {vertices : VertexBank refined} {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
  {coordinates : Coordinates refined} {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {sources : PuncturedFaces.CellMeshes.InverseSources cells savedPolynomial constants ceiling}
  {current start : Nat} {coefficients : GaussianVector curve.differentialDimension}

/-- The original common ordinary payment and its primitive bank for one period stage. -/
public abbrev PeriodStage (rows : curve.RowPolynomials coefficients)
    (models : LeafModels coordinates sources current start) (stage : Nat) :=
  (paid : LeafRefinements models (quarterRadius 1 stage)) × LeafPrimitives rows models paid.stage

/-- Select the common paid leaf stage and prepare its original primitive bank once. -/
public def preparePeriodStage (rows : curve.RowPolynomials coefficients)
    (models : LeafModels coordinates sources current start) (stage : Nat) : PeriodStage rows models stage :=
  preparePaidLeafPrimitives rows models (quarterRadius 1 stage) (quarterRadius_pos (by decide) stage)

variable {rows : curve.RowPolynomials coefficients} {models : LeafModels coordinates sources current start}
  (saved : (stage : Nat) → PeriodStage rows models stage) (assembly : Incidence meshes)

/-- The exact period program of one original directed ordinary face side.

Both stage observations use the saved leaf primitive bank at its own
paid refinement stage. The source keeps its original face and both
ordered corners in the assembly.
-/
public abbrev PeriodSource (source : SourceEdge assembly.count) :=
  { program : RefinementProgram // ∀ stage, (program.model stage).aggregateAllowance = 0 ∧
    (program.model stage).integralSample = source.increment ((saved stage).2.cornerValues assembly) }

/-- Build the existing coherent source program from the exact staged ordinary caches. -/
public def preparePeriodSource (ordered : sources.depth ≤ chosenDepth) (source : SourceEdge assembly.count) :
    PeriodSource saved assembly source :=
  let position := Coordinates.sourcePosition refined coordinates assembly source
  let retained := (((models.get position.1).get position.2.1).get position.2.2.1).2.val
  let bounds := rows.prepareBoundaryPayment retained
  let paid := fun stage => (saved stage).1
  let primitives := fun stage => (saved stage).2
  ⟨prepareSourceRefinement paid primitives assembly ordered source bounds,
    fun stage => ⟨prepareSourceRefinement_allowance paid primitives assembly ordered source bounds stage,
      prepareSourceRefinement_sample paid primitives assembly ordered source bounds stage⟩⟩

/-- Use the original paid ordinary bank as the source family of its retained assembly. -/
public def prepareChartSources (ordered : sources.depth ≤ chosenDepth) : ChartSourceFamily assembly.count :=
  ⟨fun stage => (saved stage).2.cornerValues assembly, preparePeriodSource saved assembly ordered⟩

end PuncturedFaces.CellMeshes.Refinement.Coordinates.LeafPrimitives
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
