module

public import Purelib.Curves.Superelliptic.Branches.Holes.ParameterPoint
import Purelib.Curves.Superelliptic.Branches.Holes.Sampling
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Geometry.Rational.Affine.Reparameterization
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Cast
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.GCD
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Affine chords between retained original parameter points

The original nominal parents, retained caches and ordered occurrences stay
unchanged. Construction, quantitative laws and exact readbacks remain in
the same mathematical namespaces.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box
open Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box (largeSquareBox)
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Equivalence (Comparison NamedEquivalent)
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_antitone quarterRadius_pos quarterRadius_nonneg quarterRadius_le_scale)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Riemann.Branches.ClearSheetContinuation
open Framed (ChartDomains)

variable {capSquare : Purelib.Geometry.Rational.Box}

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

/-- The two complete cached original packet points forming one rational parameter chord. -/
abbrev ParameterChord (overlaps : BranchOverlaps cycle start capSquare) (stage : Nat) : Type 2 :=
  ParameterPoint overlaps stage × ParameterPoint overlaps stage

namespace ParameterChord

variable {overlaps : BranchOverlaps cycle start capSquare} {stage : Nat}

/-- The original ordered unit-interval endpoints underlying the same cached chord. -/
@[expose] def interval (chord : ParameterChord overlaps stage) : Subdivision.ParameterEdge :=
  ⟨chord.1.endpoint, chord.2.endpoint⟩

/-- The original rational line parameter interpolated between the same retained chord endpoints. -/
@[expose] def parameter (chord : ParameterChord overlaps stage) (time : Fraction.Rational) : Fraction.Rational :=
  chord.1.endpoint.parameter + (chord.2.endpoint.parameter - chord.1.endpoint.parameter) * time

/-- The cached affine segment follows its original indexed packet edge at the same interpolated parameter. -/
theorem affine_point_eq (chord : ParameterChord overlaps stage) (index : Fin cycle.edges.length)
    (time : Fraction.Rational) :
    Affine.line (chord.1.affine index) (chord.2.affine index - chord.1.affine index) time =
      (boundary.occurrence (cycle.source index).position).point (chord.parameter time) := by
  rewrite [chord.1.affine_eq_line index, chord.2.affine_eq_line index,
    Affine.Reparameterization.line_segment]
  exact (source_point cycle index (chord.parameter time)).symm

/-- The actual rational chord at an original packet edge and unit parameter. -/
@[expose] def point (chord : ParameterChord overlaps stage) (index : Fin cycle.edges.length)
    (time : Fraction.Rational) : Gaussian.Basic.Canonical :=
  Affine.line (chord.1.get index) (chord.2.get index - chord.1.get index) time

/-- Every unit point of a retained rational chord stays in the same original branch cap. -/
theorem inside (chord : ParameterChord overlaps stage) (index : Fin cycle.edges.length)
    {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    overlaps.cap.box.Contains (chord.point index time) :=
  Box.contains_line (chord.1.inside index) (chord.2.inside index) inside

/-- Every point of an original parameter chord remains in its same retained sheet source box. -/
theorem inside_sheetBox (chord : ParameterChord overlaps stage) (index : Fin cycle.edges.length)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    (chord.1.sheetBox index).Contains (chord.point index time) := by
  have last := chord.2.get_inside_sheetBox index
  rewrite [← chord.1.sheetBox_same chord.2 index] at last
  exact Geometry.Rational.Box.contains_line (chord.1.get_inside_sheetBox index) last unit

/-- Original chord readings on distinct sheets over the same occurrence cannot coincide.

Both complete segments stay in their original separated source-frame
boxes. The retained labels identify those boxes even at independent
sample stages and independently chosen unit parameters.
-/
theorem ne_of_sheet_labels {otherStage : Nat} (first : ParameterChord overlaps stage)
    (last : ParameterChord overlaps otherStage) {firstIndex lastIndex : Fin cycle.edges.length}
    (position : (cycle.source firstIndex).position = (cycle.source lastIndex).position)
    (different : (cycle.source firstIndex).sheet ≠ (cycle.source lastIndex).sheet)
    {firstTime lastTime : Fraction.Rational} (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1)
    (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) : first.point firstIndex firstTime ≠ last.point lastIndex lastTime :=
  (first.1.sheetBox_separated last.1 position different).points_ne
    (first.inside_sheetBox firstIndex firstUnit) (last.inside_sheetBox lastIndex lastUnit)

/-- A retained chord's interpolation error is controlled by its original quadratic graph remainders.

The actual reading is taken at the same interpolated affine parameter.
Both endpoint expansions use its identical derivative values, so their
first-order terms cancel along the chord. Only the two quadratic
remainders and their explicit finite residual payments remain.
-/
theorem interpolation_error_bound_of_residual (sampling : ParameterSampling overlaps requested)
    (chord : ParameterChord overlaps stage) {sampleStage : Nat} (sample : ParameterPoint overlaps sampleStage)
    (index : Fin cycle.edges.length) {time width residual : Fraction.Rational}
    (inside : 0 ≤ time ∧ time ≤ 1) (atTime : sample.endpoint.parameter = chord.parameter time)
    (firstSmall : (chord.1.endpoint.parameter - sample.endpoint.parameter) ^ 2 ≤ width)
    (lastSmall : (chord.2.endpoint.parameter - sample.endpoint.parameter) ^ 2 ≤ width)
    (paid : quarterRadius 1 stage + quarterRadius 1 sampleStage ≤ residual) :
    Gaussian.Norm.Basic.normSq (chord.point index time - sample.get index) ≤
      4 * overlaps.remainderBound index width residual := by
  let sourceSlope := (Dense.Gaussian.GCD.derivative curve.polynomial).eval (sample.affine index)
  let targetSlope := (Dense.Gaussian.GCD.derivative sampling.powerPolynomial).eval (sample.get index)
  let firstRemainder := chord.1.get index - sample.get index -
    sourceSlope * (chord.1.affine index - sample.affine index) / targetSlope
  let lastRemainder := chord.2.get index - sample.get index -
    sourceSlope * (chord.2.affine index - sample.affine index) / targetSlope
  have firstBound := chord.1.interval_remainder_bound sampling sample index firstSmall
    paid
  have lastBound := chord.2.interval_remainder_bound sampling sample index lastSmall
    paid
  have affine : sample.affine index =
      Affine.line (chord.1.affine index) (chord.2.affine index - chord.1.affine index) time :=
    (sample.affine_eq index).trans
      ((congrArg (fun parameter => (boundary.occurrence (cycle.source index).position).point parameter)
        atTime).trans (chord.affine_point_eq index time).symm)
  have identity : chord.point index time - sample.get index =
      Affine.line firstRemainder (lastRemainder - firstRemainder) time := by
    change chord.1.get index + Cast.Path.ofCoordinate time * (chord.2.get index - chord.1.get index) -
        sample.get index =
      (chord.1.get index - sample.get index -
        sourceSlope * (chord.1.affine index - sample.affine index) * targetSlope⁻¹) +
      Cast.Path.ofCoordinate time *
        ((chord.2.get index - sample.get index -
          sourceSlope * (chord.2.affine index - sample.affine index) * targetSlope⁻¹) -
          (chord.1.get index - sample.get index -
            sourceSlope * (chord.1.affine index - sample.affine index) * targetSlope⁻¹))
    rewrite [affine]
    unfold Affine.line
    ring1
  have convex := Affine.Segment.normSq_line_le_of_endpoint_bounds
    firstRemainder lastRemainder firstBound lastBound inside
  have weaken := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (show (1 : Fraction.Rational) ≤ 4 by decide)
    ((Gaussian.Norm.Basic.normSq_nonneg firstRemainder).trans firstBound)
  exact (congrArg Gaussian.Norm.Basic.normSq identity).trans_le
    (convex.trans ((Fraction.Field.one_mul _).symm.trans_le weaken))

/-- A chord's two actual finite residuals give its original quadratic interpolation bound. -/
theorem interpolation_error_bound (sampling : ParameterSampling overlaps requested)
    (chord : ParameterChord overlaps stage) {sampleStage : Nat} (sample : ParameterPoint overlaps sampleStage)
    (index : Fin cycle.edges.length) {time width : Fraction.Rational}
    (inside : 0 ≤ time ∧ time ≤ 1) (atTime : sample.endpoint.parameter = chord.parameter time)
    (firstSmall : (chord.1.endpoint.parameter - sample.endpoint.parameter) ^ 2 ≤ width)
    (lastSmall : (chord.2.endpoint.parameter - sample.endpoint.parameter) ^ 2 ≤ width) :
    Gaussian.Norm.Basic.normSq (chord.point index time - sample.get index) ≤
      4 * overlaps.remainderBound index width (quarterRadius 1 stage + quarterRadius 1 sampleStage) :=
  interpolation_error_bound_of_residual sampling chord sample index inside atTime firstSmall lastSmall
    (Fraction.Order.Basic.le_refl _)

end ParameterChord

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
