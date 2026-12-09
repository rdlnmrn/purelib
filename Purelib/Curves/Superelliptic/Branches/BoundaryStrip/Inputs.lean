module

public import Purelib.Curves.Superelliptic.Branches.BoundaryCurve
public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Geometry
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Gaussian.Cast

/-!
# Synchronized inputs on the original curved collar strip

The actual inner point and saved boundary input determine each fibre
stream. Its scalar readback keeps the same original synchronized
sample and affine interpolation.
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Affine
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Rational
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_pos quarterRadius_nonneg quarterRadius_eq_mul_pow)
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
  {square : Geometry.Rational.Box}
  {overlaps : BranchOverlaps cycle start square}

namespace ParameterPath.Polygon.BoundaryCurve

namespace Preparation

/-- Interpolate from the retained original inner point to the supplied actual input stream
at synchronized sample indices.

The exact origin is retained once. Original geometric subtraction,
multiplication and addition supply their existing movement and magnitude
caches; the supplied preparation and automatic collar remain value
arguments. No packet, inverse program, path or direction bank is rebuilt.
-/
public def stripInput (G : Collar.SeparatedBalancedPreparation cycle overlaps requested)
    {index : Fin G.polygon.joinedReadings.length}
    {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    (prepared : Preparation G.polygon index time unit)
    (fibreTime : Fraction.Rational) : GeometricApproximation :=
  let polygon := G.polygon
  let inner := Collar.innerPoint polygon G.collar index time
  let input := (prepared.readings.overlap (row polygon index)).input
  let origin := GeometricApproximation.exact inner
  origin.add ((GeometricApproximation.exact (Gaussian.Cast.Path.ofCoordinate fibreTime)).mul (input.sub origin))

/-- Original synchronized geometric arithmetic reads the displayed scalar affine sample. -/
private theorem strip_scalar_sample (origin : Canonical) (input : GeometricApproximation)
    (fibreTime : Fraction.Rational) (stage : Nat) :
    ((GeometricApproximation.exact origin).add
      ((GeometricApproximation.exact (Gaussian.Cast.Path.ofCoordinate fibreTime)).mul
        (input.sub (GeometricApproximation.exact origin)))).sample stage =
      Affine.line origin (input.sample stage - origin) fibreTime := by
  rewrite [GeometricApproximation.add_sample, GeometricApproximation.mul_sample,
    GeometricApproximation.sub_sample, GeometricApproximation.exact_sample]
  rfl

/-- Every sample of the original strip input agrees with its scalar affine fibre point.

The proposition quantifies the bounded original occurrence, unit edge
time, supplied preparation, rational fibre parameter and sample stage.
Its two endpoints are the saved inner point and that same input sample.
-/
@[expose] public def StripInputSamples
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) : Prop :=
  ∀ {index : Fin G.polygon.joinedReadings.length}
    {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    (prepared : Preparation G.polygon index time unit)
    (fibreTime : Fraction.Rational) (stage : Nat),
    let polygon := G.polygon
    let inner := Collar.innerPoint polygon G.collar index time
    (stripInput G prepared fibreTime).sample stage = Affine.line inner
      ((prepared.readings.overlap (row polygon index)).input.sample stage - inner) fibreTime

/-- Every strip input sample is the exact affine interpolation of the same retained inner point
and original input sample.
-/
public theorem stripInput_sample
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) :
    StripInputSamples G := by
  intro index time unit prepared fibreTime stage
  exact strip_scalar_sample
    (Collar.innerPoint G.polygon G.collar index time)
    ((prepared.readings.overlap (row G.polygon index)).input) fibreTime stage

end Preparation

end ParameterPath.Polygon.BoundaryCurve

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
