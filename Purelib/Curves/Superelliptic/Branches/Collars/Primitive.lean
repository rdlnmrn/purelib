module

public import Purelib.Curves.Superelliptic.Branches.Collars
import Purelib.Curves.Superelliptic.Branches.Holes.ParameterChord.Primitive
public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.Pullback
import Purelib.Curves.Superelliptic.Branches.ParameterPath
public import Purelib.Curves.Superelliptic.Charts.Branch.Progressive.Observations

/-! # The retained branch primitive on a realized hole collar -/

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

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.CollarPreparation

open Continuations.Lift.Cycle.BranchOverlaps.ParameterChord

variable {start : Nat} {requested : Rat.Fraction.Rational} {square : Box}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {centerStage : Nat}

/-- The paid center density and primitive on the actual realized collar's cap.

The retained overlap picks the exact original center and the chosen cap
square. Both are shared by every original chord at this mixed stage.
-/
@[expose] public def BranchPrimitive (prepared : boundary.CollarPreparation identified start requested square)
    (rows : curve.RowPolynomials coefficients) (stage : Nat) : Type :=
  (model : rows.BranchPolynomial prepared.overlaps.cap.center.coordinate stage) ×
    DensePrimitive model.polynomial prepared.overlaps.cap.box

/-- Prepare the mixed branch primitive once at the actual realized collar's retained center. -/
@[expose] public def prepareBranchPrimitive (prepared : boundary.CollarPreparation identified start requested square)
    (rows : curve.RowPolynomials coefficients) (stage : Nat) : prepared.BranchPrimitive rows stage :=
  let cap := prepared.overlaps.cap
  let model := rows.prepareBranchPolynomial cap.center.coordinate stage
  ⟨model, model.primitive cap.box⟩

/-- Compare an original outer chord's two signed primitive increments.

The realized collar supplies the actual retained chord and its sampling
stage. The original first inverse supplies the differential reading at
the caller's mixed stage, using the primitive's selected cap box.
-/
public theorem outer_chord_primitive_error
    (prepared : boundary.CollarPreparation identified start requested square)
    (entry : prepared.BranchPrimitive rows centerStage)
    (position : Fin prepared.geometry.retainedPath.chords.length)
    (index : Fin prepared.packet.2.edges.length)
    {ordinaryCoefficient : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} {ordinaryBox : Box}
    (ordinary : DensePrimitive ordinaryCoefficient ordinaryBox)
    {ordinaryStart ordinaryStop : Canonical}
    (ordinaryFirstInside : ordinaryBox.Contains ordinaryStart) (ordinaryLastInside : ordinaryBox.Contains ordinaryStop)
    (pointStage : Nat) (later : centerStage ≤ pointStage) :
    let path := prepared.geometry.retainedPath
    let chord := path.chords[position.val]'position.isLt
    let stage := path.sampling.stage
    let first := (chord.1.readings.overlap index).input.sample stage
    let last := (chord.2.readings.overlap index).input.sample stage
    let coordinate := Progressive.coordinateAt (chord.1.readings.capCoordinate index) stage
    Gaussian.Norm.Basic.normSq ((entry.2.value.eval last - entry.2.value.eval first) +
      (ordinary.value.eval ordinaryStop - ordinary.value.eval ordinaryStart)) ≤
        signedPullbackError entry.2 ordinary first last ordinaryStart ordinaryStop
          (coordinate.paidSlope.sample pointStage) (entry.1.readingAt coordinate pointStage)
          (entry.1.errorBound prepared.overlaps.cap.box) :=
  let path := prepared.geometry.retainedPath
  let chord := path.chords[position.val]'position.isLt
  signed_primitive_error chord index entry.1 entry.2 ordinary ordinaryFirstInside ordinaryLastInside pointStage later

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.CollarPreparation
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
