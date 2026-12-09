module

import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Sample
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Input
public import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Directions.Curve
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Paid short sides of the original retained outer strip samples -/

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
open Purelib.Approximation.Gaussian.Equivalence (Comparison NamedEquivalent)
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
  {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}

namespace ParameterPath.Polygon.BoundaryCurve

namespace Preparation.StripCoordinate

/-- The dyadic short-side coefficient of the original strip row. -/
@[expose] public def outerSecantScale (G : Collar.SeparatedBalancedPreparation cycle overlaps requested)
    (index : Fin G.polygon.joinedReadings.length) : Fraction.Rational :=
  let occurrence := boundary.occurrence (cycle.source (BoundaryCurve.row G.polygon index)).position
  max 1 (16 * (occurrence.movementScale + 1) / occurrence.derivativeMargin) *
    (1 / 2) ^ G.retainedPath.sampling.depth

/-- The original strip row's short-side coefficient is positive. -/
public theorem outerSecantScale_positive (G : Collar.SeparatedBalancedPreparation cycle overlaps requested)
    (index : Fin G.polygon.joinedReadings.length) : 0 < outerSecantScale G index :=
  Arithmetic.mul_pos_direct
    ((by decide : (0 : Fraction.Rational) < 1).trans_le (Basic.le_max_left 1 _))
    (Arithmetic.pow_pos_direct (by decide) _)

/-- The saved packet times transport the exact chord's original movement bound. -/
private theorem chord_movement_of_reading_times (path : ParameterPath overlaps requested)
    (chord : ParameterChord overlaps path.sampling.stage) (member : chord ∈ path.chords)
    (index : Fin cycle.edges.length) {u t : Fraction.Rational}
    (uUnit : 0 ≤ u ∧ u ≤ 1) (tUnit : 0 ≤ t ∧ t ≤ 1)
    {uTime tTime : Fraction.Rational} {uInside : 0 ≤ uTime ∧ uTime ≤ 1} {tInside : 0 ≤ tTime ∧ tTime ≤ 1}
    (atU : overlaps.At uTime uInside) (atT : overlaps.At tTime tInside)
    (uTime_eq : uTime = chord.parameter u) (tTime_eq : tTime = chord.parameter t)
    (request : Geometric.Search.Selection 1 path.sampling.stage
      ((((chord.parameter t - chord.parameter u) ^ 2) ^ 2) / 2))
    {uStage tStage : Nat} (uLater : request.stage ≤ uStage) (tLater : request.stage ≤ tStage) :
    let occurrence := boundary.occurrence (cycle.source index).position
    Gaussian.Norm.Basic.normSq ((atT.overlap index).input.sample tStage -
      (atU.overlap index).input.sample uStage) ≤
      (16 * (occurrence.movementScale + 1) / occurrence.derivativeMargin) *
        (t - u) ^ 2 * quarterRadius 1 path.sampling.depth := by
  cases uTime_eq
  cases tTime_eq
  exact path.curve_secant_movement_bound chord member index tUnit uUnit atT atU request tLater uLater

/-- A paid pair of actual outer strip samples has a short side proportional to its original clock gap.

The bound uses both supplied strip coordinates, the same original chord
request and either later stage. At fibre one the saved strip samples read
the exact corresponding original boundary packets.
-/
public theorem outer_secant_normSq
    {G : Collar.SeparatedBalancedPreparation cycle overlaps requested}
    (index : Fin G.polygon.joinedReadings.length)
    {u t : Fraction.Rational} {uUnit : 0 ≤ u ∧ u ≤ 1} {tUnit : 0 ≤ t ∧ t ≤ 1}
    {atU : Preparation G.polygon index u uUnit}
    {atT : Preparation G.polygon index t tUnit}
    {uFibre tFibre : Fraction.Rational}
    (source : StripCoordinate G atU uFibre) (target : StripCoordinate G atT tFibre)
    (uOuter : uFibre = 1) (tOuter : tFibre = 1)
    {requestSource requestTarget : Fraction.Rational}
    (sourceTime : requestSource = u) (targetTime : requestTarget = t)
    (request : Geometric.Search.Selection 1 G.retainedPath.sampling.stage
      ((((BoundaryCurve.chord G.polygon index).parameter requestTarget -
        (BoundaryCurve.chord G.polygon index).parameter requestSource) ^ 2) ^ 2 / 2))
    {uStage tStage : Nat} (uLater : request.stage ≤ uStage) (tLater : request.stage ≤ tStage) :
    Gaussian.Norm.Basic.normSq (target.input.sample tStage - source.input.sample uStage) ≤
      (outerSecantScale G index * (t - u)) ^ 2 := by
  cases sourceTime
  cases targetTime
  let polygon := G.polygon
  let path := G.retainedPath
  let row := BoundaryCurve.row polygon index
  let chord := BoundaryCurve.chord polygon index
  let occurrence := boundary.occurrence (cycle.source row).position
  let coefficient := 16 * (occurrence.movementScale + 1) / occurrence.derivativeMargin
  let bound := max 1 coefficient
  let step := (1 / 2 : Fraction.Rational) ^ path.sampling.depth
  let origin := Collar.innerPoint polygon G.collar index u
  let finish := Collar.innerPoint polygon G.collar index t
  let first := (atU.readings.overlap row).input.sample uStage
  let last := (atT.readings.overlap row).input.sample tStage
  have firstRead := (source.sample uStage).trans
    ((congrArg (Affine.line origin (first - origin)) uOuter).trans (Affine.line_one origin first))
  have lastRead := (target.sample tStage).trans
    ((congrArg (Affine.line finish (last - finish)) tOuter).trans (Affine.line_one finish last))
  have parameterAt (time : Fraction.Rational) : BoundaryCurve.parameter polygon index time = chord.parameter time :=
    BoundaryCurve.parameter_read polygon index time
  have raw := chord_movement_of_reading_times path chord (BoundaryCurve.chord_mem polygon index) row uUnit tUnit
    atU.readings atT.readings (parameterAt u) (parameterAt t) request uLater tLater
  have occurrenceBound : coefficient ≤ bound := Basic.le_max_right 1 coefficient
  have squaredStep : quarterRadius 1 path.sampling.depth = step ^ 2 :=
    (quarterRadius_eq_mul_pow 1 path.sampling.depth).trans
      ((Fraction.Field.one_mul _).trans (Dyadic.half_pow_sq path.sampling.depth).symm)
  have oneLe : (1 : Fraction.Rational) ≤ bound := Basic.le_max_left 1 coefficient
  have scaleNonnegative : 0 ≤ bound := (by decide : (0 : Fraction.Rational) ≤ 1).trans oneLe
  have squaredBound : bound ≤ bound ^ 2 :=
    (Fraction.Field.one_mul bound).symm.trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_right_direct oneLe scaleNonnegative).trans_eq (by ring1))
  have enlarged := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_right_direct (occurrenceBound.trans squaredBound)
      (Arithmetic.sq_nonneg_direct (t - u)))
    (quarterRadius_nonneg (by decide : (0 : Fraction.Rational) ≤ 1) path.sampling.depth)
  have final : bound ^ 2 * (t - u) ^ 2 * quarterRadius 1 path.sampling.depth =
      (outerSecantScale G index * (t - u)) ^ 2 := by
    have scale : outerSecantScale G index = bound * step := rfl
    rewrite [squaredStep, scale]
    ring1
  have normRead := congrArg₂ (fun a b => Gaussian.Norm.Basic.normSq (a - b)) lastRead firstRead
  exact normRead.trans_le (raw.trans (enlarged.trans_eq final))

end Preparation.StripCoordinate
end ParameterPath.Polygon.BoundaryCurve
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
