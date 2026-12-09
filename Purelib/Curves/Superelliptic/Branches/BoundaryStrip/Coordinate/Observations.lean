module

public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Readings
import Purelib.Curves.Superelliptic.Charts.Branch.Progressive.Observations
public import Purelib.Curves.Superelliptic.Charts.Branch.Samples
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Sample
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Gaussian.Norm.Bounds

/-!
# Observations of the original outer strip coordinate

The outer fibre clock is one. Its actual retained input samples therefore
remain in the same saved cap square. The original inverse cache supplies
the coordinate at the retained input observation.
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (Comparison NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Framed (ChartDomains)

variable {sheets : Nat}
  {DegreeShape : CoefficientPolynomial → Type}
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

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}

namespace ParameterPath.Polygon.BoundaryCurve

namespace Preparation

namespace StripCoordinate

variable {G : Collar.SeparatedBalancedPreparation cycle overlaps requested}
  {index : Fin G.polygon.joinedReadings.length}
  {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
  {prepared : Preparation G.polygon index time unit} {fibreTime : Fraction.Rational}

/-- Read the original inverse cache at the same saved strip parameter sample. -/
public def coordinateAt (retained : StripCoordinate G prepared fibreTime) (stage : Nat) :
    Coordinate overlaps.cap.neighborhoods (faces.holes[hole.val]'hole.isLt).index
      (retained.input.sample stage) (retained.inside stage) :=
  retained.coordinate.coordinateAt stage

/-- Read the original packet parameter at the outer fibre clock. -/
private theorem outer_sample (retained : StripCoordinate G prepared fibreTime) (outer : fibreTime = 1)
    (stage : Nat) : retained.input.sample stage =
      (prepared.readings.overlap (row G.polygon index)).input.sample stage := by
  let polygon := G.polygon
  let inner := Collar.innerPoint polygon G.collar index time
  let endpoint := (prepared.readings.overlap (row polygon index)).input.sample stage
  exact (retained.sample stage).trans ((congrArg (Affine.line inner (endpoint - inner)) outer).trans
    (Affine.line_one inner endpoint))

/-- At the outer fibre clock the actual input observation belongs to the retained cap square. -/
public theorem outer_inside (retained : StripCoordinate G prepared fibreTime) (outer : fibreTime = 1)
    (stage : Nat) : overlaps.cap.box.Contains (retained.input.sample stage) :=
  (retained.outer_sample outer stage).symm ▸
    prepared.readings.cap_inside (row G.polygon index) stage

/-- At the outer fibre clock the original packet's parameter stays apart from zero. -/
public theorem outer_nonzero (retained : StripCoordinate G prepared fibreTime) (outer : fibreTime = 1)
    (stage : Nat) : retained.input.sample stage ≠ 0 :=
  (retained.outer_sample outer stage).symm ▸
    prepared.readings.parameter_nonzero (row G.polygon index) stage

/-- Pay the retained strip base image against a matched exact host endpoint.

The named comparison keeps the same stored base program. Its selected
sample floors apply to the original geometric stream and the exact host
value at their independent starting indices.
-/
public def compareExactBase (retained : StripCoordinate G prepared fibreTime)
    {host : Canonical} (matched : NamedEquivalent retained.image.1.name (Named.exact host))
    (inputStart hostStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :
    Comparison retained.coordinate.geometric.toApproximation (GeometricApproximation.exact host).toApproximation
      inputStart hostStart target :=
  let geometry := retained.coordinate.geometric
  let exactHost := GeometricApproximation.exact host
  let read : retained.image.1.name = geometry.toApproximation.toNamed :=
    (congrArg (fun pair : CoherentNamed × CoherentNamed => pair.1.name) retained.image_eq).trans rfl
  let agreement := (matched.transport read rfl).trans
    (Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric.exact_equivalent host)
  (geometry.equivalent_of_named exactHost agreement).compare inputStart hostStart target positive

/-- Compare the paid base reading of the original strip to the exact endpoint of an already matched host.

The original finite comparison pays the two base readings at their
retained floors. The additional term is only the cost of reading the
same inverse cache at its independently selected coordinate stage.
-/
public theorem paid_reading_near_exact_base (retained : StripCoordinate G prepared fibreTime)
    {host : Canonical} {firstStart hostStart : Nat} {target : Fraction.Rational}
    (comparison : Comparison retained.coordinate.geometric.toApproximation
      (GeometricApproximation.exact host).toApproximation firstStart hostStart target)
    {inputStage : Nat} (later : comparison.leftIndex ≤ inputStage) (inverseStage : Nat) :
    normSq ((retained.coordinateAt inputStage).paidReading inverseStage - host) ≤
      2 * (retained.coordinate.geometric.errorScale *
        (quarterRadius 1 inverseStage + quarterRadius 1 inputStage) + target) := by
  let paid := (retained.coordinateAt inputStage).paidReading inverseStage
  let native := retained.coordinate.geometric.sample inputStage
  have owned : normSq (paid - native) ≤ retained.coordinate.geometric.errorScale *
      (quarterRadius 1 inverseStage + quarterRadius 1 inputStage) :=
    retained.coordinate.coordinateAt_paid_near_geometric inputStage inverseStage
  have matched : normSq (native - (GeometricApproximation.exact host).sample comparison.rightIndex) < target :=
    comparison.close later (Nat.le_refl _)
  have hostRead : normSq (native - host) < target :=
    (congrArg (fun point => normSq (native - point))
      (GeometricApproximation.exact_sample host comparison.rightIndex)).symm.trans_lt matched
  exact (Gaussian.Norm.Bounds.normSq_sub_le_via paid native host).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct owned hostRead.le) (by decide))

end StripCoordinate

end Preparation

end ParameterPath.Polygon.BoundaryCurve

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
