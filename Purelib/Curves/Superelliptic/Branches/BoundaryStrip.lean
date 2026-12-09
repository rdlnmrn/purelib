module

public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.ComparisonSides
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Nonneighbors
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Geometry
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Directions
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Geometry.Rational.Polygon.Collar.Strip
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Nat.Order
import Purelib.Tactic.Ring

/-!
# Ordered-fibre separation on the original collar strip

The original synchronized input samples and signed margins exclude
operational equivalence between fibres at ordered edge times.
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
  {overlaps : BranchOverlaps cycle start}

namespace ParameterPath.Polygon.BoundaryCurve

namespace Preparation

/-- Both original sample fibres at every ordered pair of edge parameters are injective.

The proposition retains the supplied preparations, original chord request
and independent later sample stages. Each fibre joins its actual saved
inner point to its own sample; no equality of independent samples is assumed.
-/
@[expose] public def FibresInjective
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) : Prop :=
  ∀ (index : Fin G.polygon.joinedReadings.length)
    {u t : Fraction.Rational} {uUnit : 0 ≤ u ∧ u ≤ 1} {tUnit : 0 ≤ t ∧ t ≤ 1}
    (atU : Preparation G.polygon index u uUnit)
    (atT : Preparation G.polygon index t tUnit) (_ordered : u < t)
    (request : Geometric.Search.Selection 1 G.retainedPath.sampling.stage
      ((((BoundaryCurve.chord G.polygon index).parameter t -
        (BoundaryCurve.chord G.polygon index).parameter u) ^ 2) ^ 2 / 2))
    {uStage tStage : Nat} (_uLater : request.stage ≤ uStage) (_tLater : request.stage ≤ tStage),
    let polygon := G.polygon
    let collar := G.collar
    let source := (atU.readings.overlap (row polygon index)).input.sample uStage
    let target := (atT.readings.overlap (row polygon index)).input.sample tStage
    let innerSource := Collar.innerPoint polygon collar index u
    let innerTarget := Collar.innerPoint polygon collar index t
    Function.Injective (Affine.line innerSource (source - innerSource)) ∧
      Function.Injective (Affine.line innerTarget (target - innerTarget))

/-- Each fixed actual sample at either endpoint of an ordered original secant determines an injective ruled fibre.

Both preparations and independent later sample stages are the supplied
values. The original signed inner-side margins exclude a zero direction;
the owned affine-line law then identifies fibre parameters. Distinct
preparations or independent samples at the same time are not identified.
-/
public theorem fibres_injective
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) :
    FibresInjective G := by
  intro index u t uUnit tUnit atU atT ordered request uStage tStage uLater tLater
  let polygon := G.polygon
  let collar := G.collar
  let scales := G.scales
  let source := (atU.readings.overlap (row polygon index)).input.sample uStage
  let target := (atT.readings.overlap (row polygon index)).input.sample tStage
  let innerSource := Collar.innerPoint polygon collar index u
  let innerTarget := Collar.innerPoint polygon collar index t
  let margin := (t - u) * scales.ratio.val.val * scales.length.val *
    quarterRadius 1 G.retainedPath.sampling.depth
  have marginNonnegative : 0 ≤ margin := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct ordered.le) scales.ratio.val.property.1.le)
      scales.length.property.1.le) (quarterRadius_nonneg (by decide) _)
  have sides := secant_sides G index atU atT ordered request uLater tLater
  have sourcePositive : 0 < 80 * Triangle.determinant innerSource innerTarget source :=
    marginNonnegative.trans_lt sides.2.2.1
  have targetPositive : 0 < 80 * Triangle.determinant innerSource innerTarget target :=
    marginNonnegative.trans_lt sides.2.2.2
  have sourceNonzero : source - innerSource ≠ 0 := by
    intro zero
    have same := Gaussian.Basic.gaussian_eq_of_sub_eq_zero zero
    have degenerate : 80 * Triangle.determinant innerSource innerTarget source = 0 := by
      rewrite [same]
      simp only [-eq_self, -iff_self, Triangle.determinant]
      ring1
    exact sourcePositive.ne' degenerate
  have targetNonzero : target - innerTarget ≠ 0 := by
    intro zero
    have same := Gaussian.Basic.gaussian_eq_of_sub_eq_zero zero
    have degenerate : 80 * Triangle.determinant innerSource innerTarget target = 0 := by
      rewrite [same]
      simp only [-eq_self, -iff_self, Triangle.determinant]
      ring1
    exact targetPositive.ne' degenerate
  exact ⟨Affine.line_injective innerSource (source - innerSource) sourceNonzero,
    Affine.line_injective innerTarget (target - innerTarget) targetNonzero⟩

/-- Original strip input programs at ordered edge times are operationally distinct.

Both supplied preparations retain the same original pair-specific request.
The source fibre parameter is arbitrary, while the target parameter lies
on its closed unit fibre. The conclusion excludes a named equivalence
between these two original synchronized strip streams.
-/
@[expose] public def StripInputsNotEquivalent
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) : Prop :=
  ∀ (index : Fin G.polygon.joinedReadings.length)
    {u t : Fraction.Rational} {uUnit : 0 ≤ u ∧ u ≤ 1} {tUnit : 0 ≤ t ∧ t ≤ 1}
    (atU : Preparation G.polygon index u uUnit)
    (atT : Preparation G.polygon index t tUnit) (_ordered : u < t)
    (_request : Geometric.Search.Selection 1 G.retainedPath.sampling.stage
      ((((BoundaryCurve.chord G.polygon index).parameter t -
        (BoundaryCurve.chord G.polygon index).parameter u) ^ 2) ^ 2 / 2))
    (uFibre tFibre : Fraction.Rational) (_targetUnit : 0 ≤ tFibre ∧ tFibre ≤ 1),
    NamedEquivalent (stripInput G atU uFibre).toApproximation.toNamed
      (stripInput G atT tFibre).toApproximation.toNamed → False

/-- Strip input programs at two ordered original times are operationally distinct.

The same pair-specific request controls independent samples of both actual
preparations. Their signed margins and the original first input's cached
magnitude give one positive distance floor. A hypothetical named
equivalence compares the original synchronized strip streams below that
floor, contradicting their retained scalar sample bounds. The source
fibre parameter is arbitrary; the target lies on its closed unit fibre.
-/
public theorem stripInput_not_equivalent_of_lt
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) :
    StripInputsNotEquivalent G := by
  intro index u t uUnit tUnit atU atT ordered request uFibre tFibre targetUnit
  let polygon := G.polygon
  let collar := G.collar
  let scales := G.scales
  let innerSource := Collar.innerPoint polygon collar index u
  let innerTarget := Collar.innerPoint polygon collar index t
  let input := (atU.readings.overlap (row polygon index)).input
  let margin := (t - u) * scales.ratio.val.val * scales.length.val *
    quarterRadius 1 G.retainedPath.sampling.depth
  let normalAllowance := 2 * (input.centerBound + Gaussian.Norm.Basic.normSq innerSource)
  let bound := normalAllowance + 1
  have marginPositive : 0 < margin := Arithmetic.mul_pos_direct
    (Arithmetic.mul_pos_direct
      (Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct ordered) scales.ratio.val.property.1)
      scales.length.property.1) (quarterRadius_pos (by decide) _)
  have allowanceNonnegative : 0 ≤ normalAllowance := Arithmetic.mul_nonneg_direct
    (show (0 : Fraction.Rational) ≤ 2 by decide)
    ((show (0 : Fraction.Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct input.centerBound_nonneg (Gaussian.Norm.Basic.normSq_nonneg innerSource)))
  have boundPositive : 0 < bound := Arithmetic.add_pos_of_nonneg_of_pos_direct allowanceNonnegative (by decide)
  have allowanceBound : normalAllowance ≤ bound :=
    (show normalAllowance = normalAllowance + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl normalAllowance) (show (0 : Fraction.Rational) ≤ 1 by decide))
  have scalePositive : (0 : Fraction.Rational) < 80 :=
    Fraction.Cast.Order.natCast_pos_direct (n := 80) (by decide)
  let floor := margin ^ 2 / ((80 : Fraction.Rational) ^ 2 * bound)
  have floorPositive : 0 < floor := Field.div_pos_direct (Arithmetic.pow_pos_direct marginPositive 2)
    (Arithmetic.mul_pos_direct (Arithmetic.pow_pos_direct scalePositive 2) boundPositive)
  let firstStream := stripInput G atU uFibre
  let lastStream := stripInput G atT tFibre
  intro same
  let equivalent := GeometricApproximation.equivalent_of_named firstStream lastStream same
  let comparison := equivalent.compare request.stage request.stage floor floorPositive
  let source := input.sample comparison.leftIndex
  let target := (atT.readings.overlap (row polygon index)).input.sample comparison.rightIndex
  have sourceBound : Gaussian.Norm.Basic.normSq (source - innerSource) ≤ bound :=
    ((Gaussian.Norm.Bounds.normSq_sub_le_two source innerSource).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct (input.sample_bounded comparison.leftIndex)
          (Basic.le_refl (Gaussian.Norm.Basic.normSq innerSource))) (show (0 : Fraction.Rational) ≤ 2 by decide))).trans
      allowanceBound
  have sides := secant_sides G index atU atT ordered request comparison.left_ge comparison.right_ge
  have outerPositive : 0 < Triangle.determinant innerSource target source :=
    Arithmetic.pos_of_mul_pos_right_direct (marginPositive.trans sides.1) (show (0 : Fraction.Rational) ≤ 16 by decide)
  have outerMargin : margin ≤ 80 * Triangle.determinant innerSource target source := sides.1.le.trans
    (Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Fraction.Cast.Order.natCast_le_direct (m := 16) (n := 80) (by decide)) outerPositive.le)
  have lower := Rational.Polygon.Collar.ruled_fibres_distance_lower innerSource innerTarget source target
    (sourceTime := uFibre) (targetTime := tFibre) marginPositive.le scalePositive boundPositive
    sides.2.2.1.le outerMargin sourceBound targetUnit
  have close := comparison.close (Nat.le_refl _) (Nat.le_refl _)
  have firstSample : firstStream.toApproximation.sample comparison.leftIndex =
      Affine.line innerSource (source - innerSource) uFibre :=
    (GeometricApproximation.toApproximation_sample firstStream comparison.leftIndex).trans
      (stripInput_sample G atU uFibre comparison.leftIndex)
  have lastSample : lastStream.toApproximation.sample comparison.rightIndex =
      Affine.line innerTarget (target - innerTarget) tFibre :=
    (GeometricApproximation.toApproximation_sample lastStream comparison.rightIndex).trans
      (stripInput_sample G atT tFibre comparison.rightIndex)
  have samples := congrArg₂ (fun first last : Canonical => Gaussian.Norm.Basic.normSq (first - last))
    firstSample lastSample
  have scalarClose := samples.symm.trans_lt close
  have reverseClose := (Gaussian.Norm.Bounds.normSq_sub_symm
    (Affine.line innerTarget (target - innerTarget) tFibre)
    (Affine.line innerSource (source - innerSource) uFibre)).trans_lt scalarClose
  exact reverseClose.not_ge lower

end Preparation

end ParameterPath.Polygon.BoundaryCurve

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
