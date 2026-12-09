module

import Purelib.Curves.Superelliptic.Branches.BoundaryStrip
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Inputs
public import Purelib.Curves.Superelliptic.Branches.BoundaryCurve
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Directions.Curve
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Geometry
public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Geometric.Apart
import Purelib.Approximation.Gaussian.Geometric.Equivalence
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Order
public import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Geometry.Rational.Affine.Triangle.Bounds
import Purelib.Tactic.Ring

/-!
# Operational injectivity of an original prepared strip fibre

One supplied boundary preparation determines both strip input programs.
A positive remaining edge-time gap, or the full gap at the terminal time,
gives a positive normal floor using the same original secant request.
The exact affine distance law and original geometric apart-tail theorem
separate distinct rational fibre parameters operationally.
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Affine
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Rational
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_pos)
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
  {overlaps : BranchOverlaps cycle start}

namespace ParameterPath.Polygon.BoundaryCurve

namespace Preparation

/-- A later positive normal floor separates distinct fibre parameters using the same prepared input.

The original synchronized affine distance law gives a positive difference
floor at each common stage. The retained original apart-tail certificate
then excludes a comparison with independent later sample indices.
-/
private theorem stripInput_not_equivalent_of_normal_floor
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested)
    {index : Fin G.polygon.joinedReadings.length}
    {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    (prepared : Preparation G.polygon index time unit)
    (stageFloor : Nat) (normalFloor : Fraction.Rational) (normalPositive : 0 < normalFloor)
    (normalLower : ∀ stage, stageFloor ≤ stage → normalFloor ≤ Gaussian.Norm.Basic.normSq
      ((prepared.readings.overlap (row G.polygon index)).input.sample stage -
        Collar.innerPoint G.polygon G.collar index time))
    (firstFibre lastFibre : Fraction.Rational) (different : firstFibre ≠ lastFibre) :
    NamedEquivalent (stripInput G prepared firstFibre).toApproximation.toNamed
      (stripInput G prepared lastFibre).toApproximation.toNamed → False := by
  let polygon := G.polygon
  let inner := Collar.innerPoint polygon G.collar index time
  let input := (prepared.readings.overlap (row polygon index)).input
  let firstStream := stripInput G prepared firstFibre
  let lastStream := stripInput G prepared lastFibre
  have gapNonzero : firstFibre - lastFibre ≠ 0 := by
    intro zero
    apply different
    calc
      firstFibre = (firstFibre - lastFibre) + lastFibre := by ring1
      _ = 0 + lastFibre := congrArg (fun value : Fraction.Rational => value + lastFibre) zero
      _ = lastFibre := Fraction.Field.zero_add _
  let floor := normalFloor * (firstFibre - lastFibre) ^ 2
  have floorPositive : 0 < floor :=
    Arithmetic.mul_pos_direct normalPositive (Arithmetic.exact_rational_sq_pos gapNonzero)
  let difference := firstStream.sub lastStream
  let retained := GeometricApproximation.ApartTail.ofLower difference stageFloor floor floorPositive (by
    intro index
    let stage := max stageFloor index
    have later : stageFloor ≤ stage := Data.Nat.Order.le_max_left _ _
    have sourceBound := normalLower stage later
    have lower : floor ≤ Gaussian.Norm.Basic.normSq (input.sample stage - inner) *
        (firstFibre - lastFibre) ^ 2 :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct sourceBound
        (Arithmetic.sq_nonneg_direct (firstFibre - lastFibre))
    have paired := congrArg₂ (fun first last : Canonical => Gaussian.Norm.Basic.normSq (first - last))
      (stripInput_sample G prepared firstFibre stage) (stripInput_sample G prepared lastFibre stage)
    have affine := Affine.normSq_line_sub inner (input.sample stage - inner) firstFibre lastFibre
    have original := congrArg Gaussian.Norm.Basic.normSq (firstStream.sub_sample lastStream stage)
    exact lower.trans_eq ((original.trans paired).trans affine).symm)
  intro same
  exact retained.not_equivalent (GeometricApproximation.equivalent_of_named firstStream lastStream same)

/-- A positive remaining edge-time gap gives a uniform normal floor for the same supplied preparation.

The comparison point is the original saved target preparation. Its sample
is taken at the paid request stage while the supplied input sample varies
at every later stage; only the third original secant side is consumed.
-/
private theorem stripInput_not_equivalent_below_one
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested)
    (bank : EndpointBank G.polygon)
    (index : Fin G.polygon.joinedReadings.length)
    {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    (prepared : Preparation G.polygon index time unit) (below : time < 1)
    (request : Geometric.Search.Selection 1 G.retainedPath.sampling.stage
      ((((BoundaryCurve.chord G.polygon index).parameter 1 -
        (BoundaryCurve.chord G.polygon index).parameter time) ^ 2) ^ 2 / 2))
    (firstFibre lastFibre : Fraction.Rational) (different : firstFibre ≠ lastFibre) :
    NamedEquivalent (stripInput G prepared firstFibre).toApproximation.toNamed
      (stripInput G prepared lastFibre).toApproximation.toNamed → False := by
  let polygon := G.polygon
  let collar := G.collar
  let scales := G.scales
  let innerSource := Collar.innerPoint polygon collar index time
  let innerTarget := Collar.innerPoint polygon collar index 1
  let margin := (1 - time) * scales.ratio.val.val * scales.length.val *
    quarterRadius 1 G.retainedPath.sampling.depth
  let bound := Gaussian.Norm.Basic.normSq (innerTarget - innerSource) + 1
  have marginPositive : 0 < margin := Arithmetic.mul_pos_direct
    (Arithmetic.mul_pos_direct
      (Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct below) scales.ratio.val.property.1)
      scales.length.property.1) (quarterRadius_pos (by decide) _)
  have boundPositive : 0 < bound := Arithmetic.add_pos_of_nonneg_of_pos_direct
    (Gaussian.Norm.Basic.normSq_nonneg _) (by decide)
  have edgeBound : Gaussian.Norm.Basic.normSq (innerTarget - innerSource) ≤ bound :=
    (show Gaussian.Norm.Basic.normSq (innerTarget - innerSource) =
      Gaussian.Norm.Basic.normSq (innerTarget - innerSource) + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct (Basic.le_refl _) (show (0 : Fraction.Rational) ≤ 1 by decide))
  have scalePositive : (0 : Fraction.Rational) < 80 :=
    Fraction.Cast.Order.natCast_pos_direct (n := 80) (by decide)
  let normalFloor := margin ^ 2 / ((80 : Fraction.Rational) ^ 2 * bound)
  have normalPositive : 0 < normalFloor := Field.div_pos_direct (Arithmetic.pow_pos_direct marginPositive 2)
    (Arithmetic.mul_pos_direct (Arithmetic.pow_pos_direct scalePositive 2) boundPositive)
  apply stripInput_not_equivalent_of_normal_floor G prepared request.stage normalFloor normalPositive
    ?_ firstFibre lastFibre different
  intro stage later
  let source := (prepared.readings.overlap (row polygon index)).input.sample stage
  have sides := secant_sides G index prepared (bank.target index) below request
    (uStage := stage) (tStage := request.stage) later (Nat.le_refl _)
  have referenceZero : Affine.Triangle.determinant innerSource innerTarget innerSource = 0 := by
    simp only [-eq_self, -iff_self, Affine.Triangle.determinant]
    ring1
  exact Affine.Triangle.normSq_lower_of_scaled_determinant innerSource innerTarget source innerSource
    marginPositive scalePositive boundPositive referenceZero edgeBound sides.2.2.1.le

/-- At the final edge time the original saved source preparation supplies the uniform normal floor.

The supplied preparation remains the actual target input. Its fourth
secant side is measured from the same inner target, without replacing it
by the bank's target program or identifying two endpoint samples.
-/
private theorem stripInput_not_equivalent_at_one
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested)
    (bank : EndpointBank G.polygon)
    (index : Fin G.polygon.joinedReadings.length)
    {unit : 0 ≤ (1 : Fraction.Rational) ∧ (1 : Fraction.Rational) ≤ 1}
    (prepared : Preparation G.polygon index 1 unit)
    (request : Geometric.Search.Selection 1 G.retainedPath.sampling.stage
      ((((BoundaryCurve.chord G.polygon index).parameter 1 -
        (BoundaryCurve.chord G.polygon index).parameter 0) ^ 2) ^ 2 / 2))
    (firstFibre lastFibre : Fraction.Rational) (different : firstFibre ≠ lastFibre) :
    NamedEquivalent (stripInput G prepared firstFibre).toApproximation.toNamed
      (stripInput G prepared lastFibre).toApproximation.toNamed → False := by
  let polygon := G.polygon
  let collar := G.collar
  let scales := G.scales
  let innerSource := Collar.innerPoint polygon collar index 0
  let innerTarget := Collar.innerPoint polygon collar index 1
  let margin := (1 - (0 : Fraction.Rational)) * scales.ratio.val.val * scales.length.val *
    quarterRadius 1 G.retainedPath.sampling.depth
  let bound := Gaussian.Norm.Basic.normSq (innerTarget - innerSource) + 1
  have ordered : (0 : Fraction.Rational) < 1 := by decide
  have marginPositive : 0 < margin := Arithmetic.mul_pos_direct
    (Arithmetic.mul_pos_direct
      (Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct ordered) scales.ratio.val.property.1)
      scales.length.property.1) (quarterRadius_pos (by decide) _)
  have boundPositive : 0 < bound := Arithmetic.add_pos_of_nonneg_of_pos_direct
    (Gaussian.Norm.Basic.normSq_nonneg _) (by decide)
  have edgeBound : Gaussian.Norm.Basic.normSq (innerTarget - innerSource) ≤ bound :=
    (show Gaussian.Norm.Basic.normSq (innerTarget - innerSource) =
      Gaussian.Norm.Basic.normSq (innerTarget - innerSource) + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct (Basic.le_refl _) (show (0 : Fraction.Rational) ≤ 1 by decide))
  have scalePositive : (0 : Fraction.Rational) < 80 :=
    Fraction.Cast.Order.natCast_pos_direct (n := 80) (by decide)
  let normalFloor := margin ^ 2 / ((80 : Fraction.Rational) ^ 2 * bound)
  have normalPositive : 0 < normalFloor := Field.div_pos_direct (Arithmetic.pow_pos_direct marginPositive 2)
    (Arithmetic.mul_pos_direct (Arithmetic.pow_pos_direct scalePositive 2) boundPositive)
  apply stripInput_not_equivalent_of_normal_floor G prepared request.stage normalFloor normalPositive
    ?_ firstFibre lastFibre different
  intro stage later
  let target := (prepared.readings.overlap (row polygon index)).input.sample stage
  have sides := secant_sides G index (bank.source index) prepared ordered request
    (uStage := request.stage) (tStage := stage) (Nat.le_refl _) later
  have referenceZero : Affine.Triangle.determinant innerSource innerTarget innerTarget = 0 := by
    simp only [-eq_self, -iff_self, Affine.Triangle.determinant]
    ring1
  exact Affine.Triangle.normSq_lower_of_scaled_determinant innerSource innerTarget target innerTarget
    marginPositive scalePositive boundPositive referenceZero edgeBound sides.2.2.2.le

/-- Distinct rational fibre parameters on the same original prepared input exclude named equivalence.

The complete proposition retains the original endpoint bank, bounded
occurrence and one supplied preparation. Both strip programs read that
same preparation, rather than merely equal edge-time labels.
-/
@[expose] public def StripFibresNotEquivalent
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) : Prop :=
  ∀ (_bank : EndpointBank G.polygon)
    {index : Fin G.polygon.joinedReadings.length}
    {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    (prepared : Preparation G.polygon index time unit)
    (firstFibre lastFibre : Fraction.Rational) (_different : firstFibre ≠ lastFibre),
    NamedEquivalent (stripInput G prepared firstFibre).toApproximation.toNamed
      (stripInput G prepared lastFibre).toApproximation.toNamed → False

/-- The same prepared original curve input gives an injective operational rational fibre.

A nonterminal time uses its original positive gap to the saved target;
the terminal time uses the saved source and its full positive gap. One
original pair-specific finite request is chosen in the selected branch.
The retained secant law and owned apart-tail contradiction give the claim
without a new depth request, program bank, collar or seam comparison.
-/
public theorem stripInput_not_equivalent_of_fibre_ne
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) : StripFibresNotEquivalent G := by
  intro bank index time unit prepared firstFibre lastFibre different
  let path := G.retainedPath
  let polygon := G.polygon
  let actual := BoundaryCurve.chord polygon index
  have member : actual ∈ path.chords := BoundaryCurve.chord_mem polygon index
  by_cases endpoint : time = 1
  · subst time
    let request := path.curveDirectionRequest actual member 1 0 (by decide)
    exact stripInput_not_equivalent_at_one G bank index prepared request firstFibre lastFibre different
  · have below : time < 1 :=
      ⟨unit.2, fun reverse => endpoint (Basic.le_antisymm _ _ unit.2 reverse)⟩
    let request := path.curveDirectionRequest actual member 1 time below.ne'
    exact stripInput_not_equivalent_below_one G bank index prepared below request firstFibre lastFibre different

end Preparation

end ParameterPath.Polygon.BoundaryCurve

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
