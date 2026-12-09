module

public import Purelib.Curves.Superelliptic.Branches.BoundaryCurve.Comparison
import Purelib.Curves.Superelliptic.Branches.BoundaryCurve
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Geometry
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Approximation.Gaussian.Geometric.Apart
import Purelib.Data.Nat.Order
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Geometry.Rational.Polygon.Collar.Strip
import Purelib.Tactic.Ring

/-!
# One-sided separation of adjacent strip programs

With one parameter at the common endpoint, the original endpoint sample
and the positive margin on the other edge give a distance floor for both
original strip programs.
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
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Rational
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Approximation.Gaussian.Equivalence (Comparison NamedEquivalent)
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

open Purelib.Geometry

/-- The original incoming target strip and a positive outgoing strip are operationally distinct.

This complete proposition retains the actual endpoint bank, the original
outgoing request and one endpoint Comparison. The incoming preparation is
literally the bank's retained target value. All norm bounds are the scalar
readbacks of the same original comparisonBound, uniform in sample stages.
-/
@[expose] public def StripInputFromTargetNotEquivalent
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) : Prop :=
  ∀ (bank : EndpointBank G.polygon)
    (index next : Fin G.polygon.joinedReadings.length)
    (_next_eq : next = Successor.cyclicSuccessor G.polygon.joinedReadings_pos index)
    {v : Fraction.Rational} {vUnit : 0 ≤ v ∧ v ≤ 1}
    (atV : Preparation G.polygon next v vUnit) (_positive : 0 < v)
    (request : Geometric.Search.Selection 1 G.retainedPath.sampling.stage
      ((((BoundaryCurve.chord G.polygon next).parameter v -
        (BoundaryCurve.chord G.polygon next).parameter 0) ^ 2) ^ 2 / 2))
    {firstStart lastStart : Nat} {margin bound : Fraction.Rational}
    (_comparison : Comparison
      (((bank.target index).readings.overlap (row G.polygon index)).input.toApproximation)
      (((bank.source next).readings.overlap (row G.polygon next)).input.toApproximation)
      firstStart lastStart (margin ^ 2 / bound))
    (_requestPaid : request.stage ≤ lastStart) (_marginPositive : 0 < margin) (_boundPositive : 0 < bound)
    (_paid : 160 * margin ≤ v * G.scales.ratio.val.val * G.scales.length.val *
      quarterRadius 1 G.retainedPath.sampling.depth)
    (_innerBound : Gaussian.Norm.Basic.normSq
      (Collar.innerPoint G.polygon G.collar next v -
        G.collar.inner next) ≤ bound)
    (_outerBound : ∀ stage, Gaussian.Norm.Basic.normSq
      ((atV.readings.overlap (row G.polygon next)).input.sample stage -
        G.collar.inner next) ≤ bound)
    (_normalBound : ∀ stage, Gaussian.Norm.Basic.normSq
      (((bank.target index).readings.overlap (row G.polygon index)).input.sample stage -
        G.collar.inner next) ≤ bound)
    (firstFibre lastFibre : Fraction.Rational)
    (_firstUnit : 0 ≤ firstFibre ∧ firstFibre ≤ 1) (_lastUnit : 0 ≤ lastFibre ∧ lastFibre ≤ 1),
    NamedEquivalent (stripInput G (bank.target index) firstFibre).toApproximation.toNamed
      (stripInput G atV lastFibre).toApproximation.toNamed → False

/-- A positive outgoing gap separates its strip program from the original incoming target fibre.

The same endpoint Comparison supplies the reference sample at each stage
chosen by a hypothetical strip comparison. Its left sample is therefore
literally the incoming strip's own outer sample, giving its zero margin.
The two positive outgoing margins and the original normal bound give a
positive distance floor, contradicted by the hypothetical comparison.
-/
public theorem stripInput_not_equivalent_from_target_of_comparison
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) :
    StripInputFromTargetNotEquivalent G := by
  intro bank index next next_eq v vUnit atV positive request firstStart lastStart margin bound comparison
    requestPaid marginPositive boundPositive paid innerBound outerBound normalBound firstFibre lastFibre
    firstUnit lastUnit
  let polygon := G.polygon
  let collar := G.collar
  let ratio := G.scales.ratio.val.val
  let length := G.scales.length.val
  let squaredstep := quarterRadius 1 G.retainedPath.sampling.depth
  let join := collar.inner next
  let innerTarget := Collar.innerPoint polygon collar next v
  let firstStream := stripInput G (bank.target index) firstFibre
  let lastStream := stripInput G atV lastFibre
  let floor := margin ^ 2 / bound
  have floorPositive : 0 < floor := Field.div_pos_direct
    (Arithmetic.pow_pos_direct marginPositive 2) boundPositive
  have one : Collar.innerPoint polygon collar index 1 = join :=
    ((Collar.inner_point_eq polygon collar index 1).trans (Affine.line_one _ _)).trans
      (congrArg collar.inner next_eq.symm)
  have lower : ∀ {firstStage lastStage : Nat}, comparison.leftIndex ≤ firstStage →
      comparison.rightIndex ≤ lastStage → floor ≤
        Gaussian.Norm.Basic.normSq (lastStream.sample lastStage - firstStream.sample firstStage) := by
    intro firstStage lastStage firstLater lastLater
    let source := ((bank.target index).readings.overlap (row polygon index)).input.sample firstStage
    let target := (atV.readings.overlap (row polygon next)).input.sample lastStage
    have queryLater : request.stage ≤ lastStage := requestPaid.trans (comparison.right_ge.trans lastLater)
    have sides := outgoing_sides_of_comparison polygon collar ratio length squaredstep
      (secant_sides G) bank index next atV positive request comparison requestPaid
      marginPositive boundPositive paid (incomingStage := firstStage) (outgoingStage := lastStage)
      (queryStage := lastStage) firstLater lastLater queryLater innerBound (outerBound lastStage)
    have zeroInner : (0 : Fraction.Rational) ≤ Affine.Triangle.determinant join join source := by
      have zero : Affine.Triangle.determinant join join source = 0 := by
        simp only [-eq_self, -iff_self, Affine.Triangle.determinant]
        ring1
      rewrite [zero]
      exact Basic.le_refl _
    have zeroOuter : (0 : Fraction.Rational) ≤ Affine.Triangle.determinant join source source := by
      have zero : Affine.Triangle.determinant join source source = 0 := by
        simp only [-eq_self, -iff_self, Affine.Triangle.determinant]
        ring1
      rewrite [zero]
      exact Basic.le_refl _
    have marginNonnegative : 0 ≤ (0 : Fraction.Rational) + margin := by
      rewrite [Fraction.Field.zero_add]
      exact marginPositive.le
    have lower := Rational.Polygon.Collar.neighboring_fibres_distance_lower join join innerTarget source source target
      (incomingTime := firstFibre) (outgoingTime := lastFibre) (incomingMargin := 0) (outgoingMargin := margin)
      (bound := bound) marginNonnegative boundPositive zeroInner zeroOuter sides.1.le sides.2.le
      (normalBound firstStage) firstUnit lastUnit
    rewrite [Fraction.Field.zero_add] at lower
    have firstSample : firstStream.sample firstStage = Affine.line join (source - join) firstFibre :=
      (stripInput_sample G (bank.target index) firstFibre firstStage).trans
        (congrArg (fun origin : Canonical => Affine.line origin (source - origin) firstFibre) one)
    have lastSample : lastStream.sample lastStage = Affine.line innerTarget (target - innerTarget) lastFibre :=
      stripInput_sample G atV lastFibre lastStage
    have samples := congrArg₂ (fun lastPoint firstPoint : Canonical => Gaussian.Norm.Basic.normSq
      (lastPoint - firstPoint)) lastSample firstSample
    exact lower.trans_eq samples.symm
  let sharedStart := max comparison.leftIndex comparison.rightIndex
  let difference := firstStream.sub lastStream
  let retained := GeometricApproximation.ApartTail.ofLower difference sharedStart floor floorPositive (by
    intro index
    let stage := max sharedStart index
    have sharedLater : sharedStart ≤ stage := Data.Nat.Order.le_max_left _ _
    have firstLater : comparison.leftIndex ≤ stage :=
      (Data.Nat.Order.le_max_left _ _).trans sharedLater
    have lastLater : comparison.rightIndex ≤ stage :=
      (Data.Nat.Order.le_max_right _ _).trans sharedLater
    have diagonal := lower (firstStage := stage) (lastStage := stage) firstLater lastLater
    have orientation := Gaussian.Norm.Bounds.normSq_sub_symm
      (lastStream.sample stage) (firstStream.sample stage)
    have original := congrArg Gaussian.Norm.Basic.normSq (firstStream.sub_sample lastStream stage)
    exact (diagonal.trans_eq orientation).trans_eq original.symm)
  intro same
  exact retained.not_equivalent (GeometricApproximation.equivalent_of_named firstStream lastStream same)

/-- An incoming positive strip and the original outgoing source fibre are operationally distinct.

This complete proposition retains the actual endpoint bank, the original
incoming request and one endpoint Comparison. The outgoing preparation is
literally the bank's retained source value at zero. The scalar norm bounds
are read from the same original comparisonBound at independent stages.
-/
@[expose] public def StripInputToSourceNotEquivalent
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) : Prop :=
  ∀ (bank : EndpointBank G.polygon)
    (index next : Fin G.polygon.joinedReadings.length)
    (_next_eq : next = Successor.cyclicSuccessor G.polygon.joinedReadings_pos index)
    {u : Fraction.Rational} {uUnit : 0 ≤ u ∧ u ≤ 1}
    (atU : Preparation G.polygon index u uUnit) (_below : u < 1)
    (request : Geometric.Search.Selection 1 G.retainedPath.sampling.stage
      ((((BoundaryCurve.chord G.polygon index).parameter 1 -
        (BoundaryCurve.chord G.polygon index).parameter u) ^ 2) ^ 2 / 2))
    {firstStart lastStart : Nat} {margin bound : Fraction.Rational}
    (_comparison : Comparison
      (((bank.target index).readings.overlap (row G.polygon index)).input.toApproximation)
      (((bank.source next).readings.overlap (row G.polygon next)).input.toApproximation)
      firstStart lastStart (margin ^ 2 / bound))
    (_requestPaid : request.stage ≤ firstStart) (_marginPositive : 0 < margin) (_boundPositive : 0 < bound)
    (_paid : 160 * margin ≤ (1 - u) * G.scales.ratio.val.val * G.scales.length.val *
      quarterRadius 1 G.retainedPath.sampling.depth)
    (_innerBound : Gaussian.Norm.Basic.normSq
      (Collar.innerPoint G.polygon G.collar index u -
        G.collar.inner next) ≤ bound)
    (_outerBound : ∀ stage, Gaussian.Norm.Basic.normSq
      ((atU.readings.overlap (row G.polygon index)).input.sample stage -
        G.collar.inner next) ≤ bound)
    (_normalBound : ∀ stage, Gaussian.Norm.Basic.normSq
      (((bank.source next).readings.overlap (row G.polygon next)).input.sample stage -
        G.collar.inner next) ≤ bound)
    (firstFibre lastFibre : Fraction.Rational)
    (_firstUnit : 0 ≤ firstFibre ∧ firstFibre ≤ 1) (_lastUnit : 0 ≤ lastFibre ∧ lastFibre ≤ 1),
    NamedEquivalent (stripInput G atU firstFibre).toApproximation.toNamed
      (stripInput G (bank.source next) lastFibre).toApproximation.toNamed → False

/-- A positive incoming gap separates its strip program from the original outgoing source fibre.

The same endpoint Comparison supplies the actual outgoing reference at
both stages selected by a hypothetical strip comparison. That reference
is literally the outgoing strip's own sample, so its two weak margins
are zero. The positive incoming margin gives the original floor m²/B.
-/
public theorem stripInput_not_equivalent_to_source_of_comparison
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) :
    StripInputToSourceNotEquivalent G := by
  intro bank index next next_eq u uUnit atU below request firstStart lastStart margin bound comparison
    requestPaid marginPositive boundPositive paid innerBound outerBound normalBound firstFibre lastFibre
    firstUnit lastUnit
  let polygon := G.polygon
  let collar := G.collar
  let ratio := G.scales.ratio.val.val
  let length := G.scales.length.val
  let squaredstep := quarterRadius 1 G.retainedPath.sampling.depth
  let join := collar.inner next
  let innerSource := Collar.innerPoint polygon collar index u
  let firstStream := stripInput G atU firstFibre
  let lastStream := stripInput G (bank.source next) lastFibre
  let floor := margin ^ 2 / bound
  have floorPositive : 0 < floor := Field.div_pos_direct
    (Arithmetic.pow_pos_direct marginPositive 2) boundPositive
  have zero : Collar.innerPoint polygon collar next 0 = join :=
    (Collar.inner_point_eq polygon collar next 0).trans (Affine.line_zero _ _)
  have lower : ∀ {firstStage lastStage : Nat}, comparison.leftIndex ≤ firstStage →
      comparison.rightIndex ≤ lastStage → floor ≤
        Gaussian.Norm.Basic.normSq (lastStream.sample lastStage - firstStream.sample firstStage) := by
    intro firstStage lastStage firstLater lastLater
    let source := (atU.readings.overlap (row polygon index)).input.sample firstStage
    let target := ((bank.source next).readings.overlap (row polygon next)).input.sample lastStage
    have queryLater : request.stage ≤ firstStage := requestPaid.trans (comparison.left_ge.trans firstLater)
    have sides := incoming_sides_of_comparison polygon collar ratio length squaredstep
      (secant_sides G) bank index next next_eq atU below request comparison requestPaid
      marginPositive boundPositive paid (incomingStage := firstStage) (outgoingStage := lastStage)
      (queryStage := firstStage) firstLater lastLater queryLater innerBound (outerBound firstStage)
    have zeroInner : (0 : Fraction.Rational) ≤ Affine.Triangle.determinant join join target := by
      have reading : Affine.Triangle.determinant join join target = 0 := by
        simp only [-eq_self, -iff_self, Affine.Triangle.determinant]
        ring1
      exact (Basic.le_refl (0 : Fraction.Rational)).trans_eq reading.symm
    have zeroOuter : (0 : Fraction.Rational) ≤ Affine.Triangle.determinant join target target := by
      have reading : Affine.Triangle.determinant join target target = 0 := by
        simp only [-eq_self, -iff_self, Affine.Triangle.determinant]
        ring1
      exact (Basic.le_refl (0 : Fraction.Rational)).trans_eq reading.symm
    have sumEq : margin + 0 = margin :=
      (Fraction.Field.add_comm _ _).trans (Fraction.Field.zero_add _)
    have marginNonnegative : 0 ≤ margin + (0 : Fraction.Rational) := marginPositive.le.trans_eq sumEq.symm
    have lower := Rational.Polygon.Collar.neighboring_fibres_distance_lower innerSource join join source target target
      (incomingTime := firstFibre) (outgoingTime := lastFibre) (incomingMargin := margin) (outgoingMargin := 0)
      (bound := bound) marginNonnegative boundPositive sides.1.le sides.2.le zeroInner zeroOuter
      (normalBound lastStage) firstUnit lastUnit
    have floorEq : (margin + 0) ^ 2 / bound = floor :=
      congrArg (fun amount : Fraction.Rational => amount ^ 2 / bound) sumEq
    have firstSample : firstStream.sample firstStage = Affine.line innerSource (source - innerSource) firstFibre :=
      stripInput_sample G atU firstFibre firstStage
    have lastSample : lastStream.sample lastStage = Affine.line join (target - join) lastFibre :=
      (stripInput_sample G (bank.source next) lastFibre lastStage).trans
        (congrArg (fun origin : Canonical => Affine.line origin (target - origin) lastFibre) zero)
    have samples := congrArg₂ (fun lastPoint firstPoint : Canonical => Gaussian.Norm.Basic.normSq
      (lastPoint - firstPoint)) lastSample firstSample
    exact (floorEq.symm.trans_le lower).trans_eq samples.symm
  let sharedStart := max comparison.leftIndex comparison.rightIndex
  let difference := firstStream.sub lastStream
  let retained := GeometricApproximation.ApartTail.ofLower difference sharedStart floor floorPositive (by
    intro index
    let stage := max sharedStart index
    have sharedLater : sharedStart ≤ stage := Data.Nat.Order.le_max_left _ _
    have firstLater : comparison.leftIndex ≤ stage :=
      (Data.Nat.Order.le_max_left _ _).trans sharedLater
    have lastLater : comparison.rightIndex ≤ stage :=
      (Data.Nat.Order.le_max_right _ _).trans sharedLater
    have diagonal := lower (firstStage := stage) (lastStage := stage) firstLater lastLater
    have orientation := Gaussian.Norm.Bounds.normSq_sub_symm
      (lastStream.sample stage) (firstStream.sample stage)
    have original := congrArg Gaussian.Norm.Basic.normSq (firstStream.sub_sample lastStream stage)
    exact (diagonal.trans_eq orientation).trans_eq original.symm)
  intro same
  exact retained.not_equivalent (GeometricApproximation.equivalent_of_named firstStream lastStream same)

end Preparation

end ParameterPath.Polygon.BoundaryCurve

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
