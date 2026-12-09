module

public import Purelib.Curves.Superelliptic.Branches.Holes.ParameterChord
public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.Pullback
public import Purelib.Curves.Superelliptic.Charts.Branch.Progressive.Observations
import Purelib.Curves.Superelliptic.Branches.Holes.ParameterPoint
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate

/-! # Mixed primitive increments along the original signed parameter chord -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Integration.Polynomial.Gaussian.Cell.Primitive (signedPullbackError)
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Geometry.Rectangle.Partition
open Purelib.Geometry.Rational
open Purelib.Topology.Polygon
open Purelib.Data.Fin.Cyclic
open Framed (ChartDomains)
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_antitone)

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : PuncturedFaces.CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

open PuncturedFaces.CellMeshes.Refinement.Exteriors
open PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle
namespace BranchOverlaps.ParameterChord

variable {capSquare : Box} {cycle : lifted.Cycle base} {start sampleStage centerStage : Nat}
  {overlaps : BranchOverlaps cycle start capSquare}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}

/-- Bound a cap primitive increment against an opposite affine primitive at the same signed chord.

The two endpoints retain their original overlap readings. The first
coordinate is selected from the cached branch inverse at the actual
sampling stage, and both endpoints pay the same retained cap square.
The mixed reading uses the caller's supplied later density stage.
-/
public theorem signed_primitive_error (chord : ParameterChord overlaps sampleStage)
    (index : Fin cycle.edges.length)
    (model : rows.BranchPolynomial overlaps.cap.center.coordinate centerStage)
    (primitive : DensePrimitive model.polynomial overlaps.cap.box)
    {ordinaryCoefficient : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} {ordinaryBox : Box}
    (ordinary : DensePrimitive ordinaryCoefficient ordinaryBox)
    {ordinaryStart ordinaryStop : Canonical}
    (ordinaryFirstInside : ordinaryBox.Contains ordinaryStart) (ordinaryLastInside : ordinaryBox.Contains ordinaryStop)
    (pointStage : Nat) (later : centerStage ≤ pointStage) :
    let first := (chord.1.readings.overlap index).input.sample sampleStage
    let last := (chord.2.readings.overlap index).input.sample sampleStage
    let coordinate := Progressive.coordinateAt (chord.1.readings.capCoordinate index) sampleStage
    Gaussian.Norm.Basic.normSq ((primitive.value.eval last - primitive.value.eval first) +
      (ordinary.value.eval ordinaryStop - ordinary.value.eval ordinaryStart)) ≤
        signedPullbackError primitive ordinary first last ordinaryStart ordinaryStop
          (coordinate.paidSlope.sample pointStage) (model.readingAt coordinate pointStage)
          (model.errorBound overlaps.cap.box) :=
  model.signed_pullback_error primitive ordinary
    (Progressive.coordinateAt (chord.1.readings.capCoordinate index) sampleStage)
    (chord.1.readings.cap_inside index sampleStage) (chord.2.readings.cap_inside index sampleStage)
    ordinaryFirstInside ordinaryLastInside pointStage later

end BranchOverlaps.ParameterChord
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
