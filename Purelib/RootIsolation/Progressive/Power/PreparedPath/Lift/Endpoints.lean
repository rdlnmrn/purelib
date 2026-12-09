module

import Purelib.Polynomial.Dense.Gaussian.Constants

public import Purelib.RootIsolation.Progressive.Power.PreparedPath.Lift
import Purelib.RootIsolation.Progressive.Power.Unit.Vertex.Preparation.Bounds
import Purelib.RootIsolation.Power.Unit.Segment.Homotopy
import Purelib.RootIsolation.Power.Unit.Segment.Clearance
import Purelib.RootIsolation.Power.Unit.Move.Budget
import Purelib.Polynomial.Winding.Polygon.Comparison
import Purelib.Geometry.Rational.Affine
import Purelib.RootIsolation.Progressive.Chamber.Path.Transport
import Purelib.Data.Nat.Positive
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Gaussian.UnitCircle.Basic
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Polynomial.Dense.Gaussian.Power.Coordinate

/-!
# Original cached endpoint connectors of a retained unit-chain lift

The source reading and terminal reading join the two actual rational
anchors inside their own original robust boxes. Their observation stages
remain independent, and every connector retains the quarter quadrance floor.
-/

public section

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.Prepared.Lift

open Purelib
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Gaussian.Norm.Nonzero (nonzero_of_normSq_eq_one)
open Purelib.Geometry.Rational
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation
open Purelib.RootIsolation.Progressive.Chamber.Frame (ChamberFrame)
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Polynomial.Winding.Polygon
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Constants (gaussianConstant)
open Purelib.Polynomial.Dense.Gaussian.Power.Coordinate (coordinatePositivePower)

variable {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
  {start finish : UnitVertex} {chain : UnitChain degree degreeTwo start finish}
  {sources : SourcePreparations chain} {terminal : UnitVertex.Prepared finish degree degreeTwo}
  {saved : UnitChain.Prepared chain sources terminal} {index : Fin degree.value}

/-- Every original source reading joins the cached lift base inside its same retained robust owner.

The stage is the actual reading index, independently of the terminal
reading stage. The complete original source cache pays the affine
homotopy and its uniform positive quarter quadrance floor.
-/
theorem source_join (lifted : Lift saved index) (sourceStage : Nat) :
    Comparison.SegmentHomotopyFormula (coordinatePositivePower (degree.value - 1)) coordinatePolynomial
      (((startPreparation chain sources terminal).robustRoots.get index).output.val.sample sourceStage) lifted.base
      start.value start.value ∧
    ∀ time, 0 ≤ time ∧ time ≤ 1 → (1 / 4 : Fraction.Rational) ≤ normSq
      (Affine.line (((startPreparation chain sources terminal).robustRoots.get index).output.val.sample sourceStage)
        (lifted.base - ((startPreparation chain sources terminal).robustRoots.get index).output.val.sample sourceStage)
          time) := by
  let vertex := start
  let source := startPreparation chain sources terminal
  let box := Power.Unit.Box.unitRobustBox (nonzero_of_normSq_eq_one vertex.unit) vertex.unit degree degreeTwo index
  have sampleInside : box.Contains ((source.robustRoots.get index).output.val.sample sourceStage) :=
    source.output_inside index sourceStage
  have baseInside : box.Contains lifted.base :=
    Eq.mpr (congrArg box.Contains lifted.base_saved) (source.anchor_inside index)
  exact ⟨Power.Unit.Segment.Homotopy.unitRobustSegmentConstantTargetHomotopy vertex.unit vertex.unit
    degree degreeTwo (UnitMoveSmall.reflexive vertex.unit degree degreeTwo) index sampleInside baseInside,
    fun time inside => Power.Unit.Segment.Clearance.unitRobustSegment_coordinate_lower
      (nonzero_of_normSq_eq_one vertex.unit) vertex.unit degree degreeTwo index sampleInside baseInside inside⟩

/-- The cached lift endpoint joins every actual terminal reading in the same saved robust owner.

This independently staged connector starts at the actual rational anchor
and ends at the supplied original cache's sample. Its parameter homotopy
and positive quadrance floor require no caller analytic premise.
-/
theorem terminal_join (lifted : Lift saved index) (terminalStage : Nat) :
    Comparison.SegmentHomotopyFormula (coordinatePositivePower (degree.value - 1)) coordinatePolynomial
      (Polygon.Chain.terminal lifted.base lifted.vertices)
      ((terminal.robustRoots.get lifted.target).output.val.sample terminalStage) finish.value finish.value ∧
    ∀ time, 0 ≤ time ∧ time ≤ 1 → (1 / 4 : Fraction.Rational) ≤ normSq
      (Affine.line (Polygon.Chain.terminal lifted.base lifted.vertices)
        ((terminal.robustRoots.get lifted.target).output.val.sample terminalStage -
          Polygon.Chain.terminal lifted.base lifted.vertices) time) := by
  let vertex := finish
  let box := Power.Unit.Box.unitRobustBox (nonzero_of_normSq_eq_one vertex.unit) vertex.unit degree degreeTwo
    lifted.target
  have sampleInside : box.Contains ((terminal.robustRoots.get lifted.target).output.val.sample terminalStage) :=
    terminal.output_inside lifted.target terminalStage
  have endpointInside : box.Contains (Polygon.Chain.terminal lifted.base lifted.vertices) :=
    Eq.mpr (congrArg box.Contains lifted.endpoint) (terminal.anchor_inside lifted.target)
  exact ⟨Power.Unit.Segment.Homotopy.unitRobustSegmentConstantTargetHomotopy vertex.unit vertex.unit
    degree degreeTwo (UnitMoveSmall.reflexive vertex.unit degree degreeTwo) lifted.target endpointInside sampleInside,
    fun time inside => Power.Unit.Segment.Clearance.unitRobustSegment_coordinate_lower
      (nonzero_of_normSq_eq_one vertex.unit) vertex.unit degree degreeTwo lifted.target endpointInside sampleInside
      inside⟩

/-- A common nonzero factor compares the actual source reading with its same cached lift base.

The original source preparation and its box-membership readbacks supply
the residual margin. The observation stage and complete cached source
owner are retained unchanged.
-/
theorem source_join_mul (lifted : Lift saved index) (sourceStage : Nat)
    (factor : Data.Gaussian.Basic.Canonical) (nonzero : factor ≠ 0) :
    Comparison.SegmentHomotopyFormula
      (gaussianConstant factor * coordinatePositivePower (degree.value - 1))
      (gaussianConstant factor * coordinatePolynomial)
      (((startPreparation chain sources terminal).robustRoots.get index).output.val.sample sourceStage)
      lifted.base start.value start.value := by
  let vertex := start
  let source := startPreparation chain sources terminal
  let box := Power.Unit.Box.unitRobustBox (nonzero_of_normSq_eq_one vertex.unit) vertex.unit degree degreeTwo index
  have sampleInside : box.Contains ((source.robustRoots.get index).output.val.sample sourceStage) :=
    source.output_inside index sourceStage
  have baseInside : box.Contains lifted.base :=
    Eq.mpr (congrArg box.Contains lifted.base_saved) (source.anchor_inside index)
  exact Power.Unit.Segment.Homotopy.unitRobustSegmentConstantTargetHomotopy_mul vertex.unit vertex.unit
    degree degreeTwo (UnitMoveSmall.reflexive vertex.unit degree degreeTwo) index sampleInside baseInside
    factor nonzero

/-- A common nonzero factor compares the cached endpoint with its actual independently staged terminal reading.

Both points lie in the original terminal robust owner. Its scalar
endpoint readback and all-stage sample containment pay the same residual
margin without identifying or replacing either retained endpoint.
-/
theorem terminal_join_mul (lifted : Lift saved index) (terminalStage : Nat)
    (factor : Data.Gaussian.Basic.Canonical) (nonzero : factor ≠ 0) :
    Comparison.SegmentHomotopyFormula
      (gaussianConstant factor * coordinatePositivePower (degree.value - 1))
      (gaussianConstant factor * coordinatePolynomial)
      (Polygon.Chain.terminal lifted.base lifted.vertices)
      ((terminal.robustRoots.get lifted.target).output.val.sample terminalStage) finish.value finish.value := by
  let vertex := finish
  let box := Power.Unit.Box.unitRobustBox (nonzero_of_normSq_eq_one vertex.unit) vertex.unit degree degreeTwo
    lifted.target
  have sampleInside : box.Contains ((terminal.robustRoots.get lifted.target).output.val.sample terminalStage) :=
    terminal.output_inside lifted.target terminalStage
  have endpointInside : box.Contains (Polygon.Chain.terminal lifted.base lifted.vertices) :=
    Eq.mpr (congrArg box.Contains lifted.endpoint) (terminal.anchor_inside lifted.target)
  exact Power.Unit.Segment.Homotopy.unitRobustSegmentConstantTargetHomotopy_mul vertex.unit vertex.unit
    degree degreeTwo (UnitMoveSmall.reflexive vertex.unit degree degreeTwo) lifted.target endpointInside sampleInside
    factor nonzero

/-- The lift's terminal label is selected by its same retained prepared path.

Both endpoint degree casts belong to the original saved preparations. The
proof composes their scalar path-action readback, without comparing large
owner records or replacing the supplied cached path.
-/
theorem target_saved (lifted : Lift saved index) :
    lifted.target = terminal.degreeIndex
      (saved.path.finalIndex (Fin.cast (startPreparation chain sources terminal).frame_degree.symm index)) := by
  let source := startPreparation chain sources terminal
  let initial := Fin.cast source.frame_degree.symm index
  have inputRead : Fin.cast (congrArg ChamberFrame.degree source.frame.property) initial =
      Fin.cast (Progressive.Power.Unit.Frame.robustChamberFrame_degree
        (nonzero_of_normSq_eq_one start.unit) start.unit degree degreeTwo).symm index := Fin.ext rfl
  have retained := saved.finalIndex initial
  apply Fin.ext
  change lifted.target.val = (saved.path.finalIndex initial).val
  exact (congrArg Fin.val lifted.target_eq).trans
    ((congrArg (fun current => (chain.toPath.finalIndex current).val) inputRead.symm).trans
      (congrArg Fin.val retained).symm)

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain.Prepared.Lift

end
