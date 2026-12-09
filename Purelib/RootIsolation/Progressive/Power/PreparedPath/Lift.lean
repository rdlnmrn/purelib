module

import Purelib.Polynomial.Dense.Gaussian.Constants

public import Purelib.RootIsolation.Progressive.Power.Unit.Chain.Path.Products
public import Purelib.Polynomial.Winding.Polygon.Phase
public import Purelib.Geometry.Rational.Polygon.Chain.Reverse
public import Purelib.RootIsolation.Progressive.Power.Unit.Chain.Lift
import Purelib.RootIsolation.Progressive.Power.Unit.Lift.Formulas
import Purelib.RootIsolation.Progressive.Power.Unit.Rebase.Geometry
import Purelib.RootIsolation.Power.Unit.Segment.Clearance
import Purelib.Geometry.Rational.Box.Separation
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Geometry.Rational.Polygon.Chain
import Purelib.Geometry.Rational.Polygon.Chain.Edges
import Purelib.Geometry.Rational.Affine
import Purelib.RootIsolation.Progressive.Power.Unit.Lift.Vertices
import Purelib.RootIsolation.Progressive.Power.Unit.Move.Path
import Purelib.Polynomial.Winding.Polygon.Comparison
import Purelib.Polynomial.Winding.Polygon.Product
import Purelib.Polynomial.Winding.Edge.Product
import Purelib.Polynomial.Power.Gaussian.Reference
import Purelib.RootIsolation.Progressive.Power.Unit.Frame
import Purelib.RootIsolation.Progressive.Power.Unit.Frame.Preparation
import Purelib.RootIsolation.Progressive.Power.Unit.Vertex
import Purelib.RootIsolation.Progressive.Power.Unit.Vertex.Preparation
import Purelib.RootIsolation.Progressive.Power.Unit.Move.Path.Preparation
import Purelib.RootIsolation.Progressive.Power.Unit.Rebase.Matching
import Purelib.RootIsolation.Progressive.Power.Unit.Rebase.Matching.Product
import Purelib.RootIsolation.Progressive.Chamber.Path.Transport

open Purelib.RootIsolation.Power.Unit

/-!
# Rational lifts decoded from the original saved unit-chain stages

The supplied source preparations, edge entries and root assignments are the
actual numerical values. Rational vertices read their saved owner/refinement
boxes. Their scalar identities reuse the original geometric proofs, while
phase data is computed from these actual vertices and uniform clearances.
-/

public section

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.Nonzero (nonzero_of_normSq_eq_one)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Rational
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation
open Purelib.RootIsolation.Progressive.Power.Unit
open Purelib.RootIsolation.Progressive.Power.Unit.Lift
open Purelib.RootIsolation.Progressive.Power.Unit.Frame (robustChamberFrame_degree)
open Purelib.RootIsolation.Progressive.Power.Unit.Rebase.Matching.Preparation (selected)
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Polynomial.Power.Gaussian
open Purelib.Polynomial.Winding.Polygon
open Purelib.Polynomial.Winding.Edge.Product (vertexProductCorrection2)
open Purelib.Polynomial.Winding.Polygon.Phase (ChainPhaseFormula)
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Constants (gaussianConstant)
open Purelib.Polynomial.Dense.Gaussian.Power.Coordinate (coordinatePositivePower)

section

variable {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}

/-- Read the original robust owner anchor from the same saved vertex root entry. -/
private def savedAnchor {vertex : UnitVertex} (saved : UnitVertex.Prepared vertex degree degreeTwo)
    (index : Fin degree.value) :
    {value : Canonical // value =
      (Power.Unit.Box.unitRobustBox (nonzero_of_normSq_eq_one vertex.unit) vertex.unit
        degree degreeTwo index).anchor} :=
  let owner := (saved.robustRoots.get index).owned.1.owner
  ⟨owner.owner.box.anchor, congrArg (fun actual => actual.box.anchor) owner.owner_eq⟩

/-- The degree occurrence at the same original robust-frame index. -/
private def frameIndex (vertex : UnitVertex) (index : Fin degree.value) :
    (vertex.frame degree degreeTwo).Index :=
  Fin.cast (robustChamberFrame_degree (nonzero_of_normSq_eq_one vertex.unit) vertex.unit degree degreeTwo).symm index

variable {left right : UnitVertex}
  (source : UnitVertex.Prepared left degree degreeTwo) (target : UnitVertex.Prepared right degree degreeTwo)
  (small : UnitMoveSmall left.unit right.unit degree degreeTwo)
  (edge : Move.Path.Preparation.Prepared left.unit right.unit degree degreeTwo small
    source.frame target.canonical target.frame)
  (roots : Move.Path.Preparation.Prepared.Roots edge target.roots)

/-- Read the actual selected original target degree occurrence of one saved move. -/
private def moveTarget (index : Fin degree.value) : Fin degree.value :=
  Fin.cast (reference_degree right.value degree) (selected (edge.get index).selection)

/-- Saved selection readback preserves the original move's scalar target occurrence. -/
private theorem moveTarget_eq (index : Fin degree.value) :
    moveTarget source target small edge index =
      Rebase.Geometry.unitMoveTargetDegreeIndexFromSource left.unit right.unit degree degreeTwo small
        (frameIndex left index) := by
  apply Fin.ext
  have original := congrArg Fin.val (edge.get index).selected_eq
  have read : Rebase.Geometry.unitMoveTransportedIndex (target := right.value) left.unit degree degreeTwo
      (frameIndex left index) =
        Fin.cast (reference_degree right.value degree).symm index := Fin.ext rfl
  change (selected (edge.get index).selection).val =
    ((Rebase.Matching.unitRebaseMatching left.unit right.unit degree degreeTwo small).forward
      (Rebase.Geometry.unitMoveTransportedIndex (target := right.value) left.unit degree degreeTwo
        (frameIndex left index))).val
  exact original.trans
    ((congrArg Fin.val
      (Rebase.Matching.unitRebaseMatching_forward left.unit right.unit degree degreeTwo small _)).symm.trans
        (congrArg (fun current =>
          ((Rebase.Matching.unitRebaseMatching left.unit right.unit degree degreeTwo small).forward current).val)
          read.symm))

/-- The three actual rational targets from the saved assignment and target source boxes.

The existing overlapPoint operation consumes the two actual retained boxes.
No source refinement, target isolation, root, move or canonical overlap
producer is called to obtain these numerical coordinates.
-/
private def movePoints (index : Fin degree.value) : Canonical × Canonical × Canonical × Canonical :=
  let original := roots.get index
  let bridge := original.assignment.selection.refined.box
  let targetIndex := moveTarget source target small edge index
  let targetSource := target.sourceStates.get targetIndex
  let endpoint := savedAnchor target targetIndex
  ⟨(savedAnchor source index).val, bridge.anchor, Box.overlapPoint bridge targetSource.val.box, endpoint.val⟩

/-- Form the three target occurrences from those already read numerical coordinates. -/
private def moveVertices (index : Fin degree.value) : List Canonical :=
  let points := movePoints source target small edge roots index
  [points.2.1, points.2.2.1, points.2.2.2]

/-- The actual saved move vertices have their original scalar coordinate readbacks.

Only the retained selected index, refinement state and source-owner box are
transported. No whole chamber-path equality is used or asserted.
-/
private theorem moveVertices_eq (index : Fin degree.value) :
    moveVertices source target small edge roots index =
      Vertices.unitMoveLiftVertices left.unit right.unit degree degreeTwo small (frameIndex left index) := by
  let original := roots.get index
  have transported : Rebase.Geometry.unitMoveTransportedIndex (target := right.value) left.unit degree degreeTwo
      (frameIndex left index) =
        Fin.cast (reference_degree right.value degree).symm index := Fin.ext rfl
  have bridge : original.assignment.selection.refined.box =
      (Rebase.Geometry.unitMoveBridgeState left.unit right.unit degree degreeTwo small
        (frameIndex left index)).box :=
    (congrArg (fun state => state.box) original.assignment_refined).trans
      ((congrArg (fun state => state.box) (edge.get index).selection.val.refined_eq).trans
        (congrArg (fun current =>
          (Rebase.Overlap.unitRebaseRefinedState left.unit right.unit degree degreeTwo small current).box)
          transported.symm))
  have targetSource : (target.sourceStates.get (moveTarget source target small edge index)).val =
      Rebase.Geometry.unitRebaseTargetSource left.unit right.unit degree degreeTwo small
        (Rebase.Geometry.unitMoveTransportedIndex (target := right.value) left.unit degree degreeTwo
          (frameIndex left index)) :=
    (target.sourceStates.get _).property.trans
      (congrArg (Power.Unit.Source.unitRobustSourceState (nonzero_of_normSq_eq_one right.unit)
        right.unit degree degreeTwo) (moveTarget_eq source target small edge index))
  have endpoint := (savedAnchor target (moveTarget source target small edge index)).property.trans
    (congrArg (fun current =>
      (Power.Unit.Box.unitRobustBox (nonzero_of_normSq_eq_one right.unit) right.unit degree degreeTwo current).anchor)
      (moveTarget_eq source target small edge index))
  have points := congrArg₂ (fun first middle : Canonical =>
    [first, middle, (savedAnchor target (moveTarget source target small edge index)).val])
      (congrArg Box.anchor bridge)
      (congrArg₂ Box.overlapPoint bridge (congrArg (fun state => state.box) targetSource))
  exact points.trans (congrArg (fun last : Canonical =>
    [(Rebase.Geometry.unitMoveBridgeState left.unit right.unit degree degreeTwo small
      (frameIndex left index)).box.anchor,
      Rebase.Geometry.unitMoveOverlapPoint left.unit right.unit degree degreeTwo small (frameIndex left index), last])
        endpoint)

/-- The actual source anchor is the original move's starting coordinate. -/
private theorem savedAnchor_eq_base (index : Fin degree.value) :
    (savedAnchor source index).val =
      Vertices.unitMoveLiftBase left.unit right.unit degree degreeTwo (frameIndex left index) := by
  have sourceIndex : Rebase.Geometry.unitMoveSourceDegreeIndexFromFrame left.unit right.unit degree degreeTwo
      (frameIndex left index) = index := Fin.ext rfl
  exact (savedAnchor source index).property.trans
    ((congrArg (fun current =>
      (Power.Unit.Box.unitRobustBox (nonzero_of_normSq_eq_one left.unit) left.unit degree degreeTwo current).anchor)
      sourceIndex).symm.trans
        (congrArg Box.anchor (Frame.robustChamberFrame_owner_box
          (nonzero_of_normSq_eq_one left.unit) left.unit degree degreeTwo (frameIndex left index))).symm)

end

section

variable {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}

/-- Compute phase turns from four supplied original coordinates and their scalar geometric readbacks.

Only the actual points enter the phase constructors. Uniform quarter
quadrance clearances come from the original robust-segment law; its owner
and index information is used solely by the retained lower-bound proofs.
-/
private def phaseAtPoints {left right : UnitVertex}
    (small : UnitMoveSmall left.unit right.unit degree degreeTwo)
    (index : (left.frame degree degreeTwo).Index) (base bridge middle finish : Canonical)
    (baseRead : base = Vertices.unitMoveLiftBase left.unit right.unit degree degreeTwo index)
    (verticesRead : [bridge, middle, finish] =
      Vertices.unitMoveLiftVertices left.unit right.unit degree degreeTwo small index) :
    ChainPhaseFormula coordinatePolynomial base [bridge, middle, finish] := by
  let sourceIndex := Rebase.Geometry.unitMoveSourceDegreeIndexFromFrame left.unit right.unit degree degreeTwo index
  let targetIndex := Rebase.Geometry.unitMoveTargetDegreeIndexFromSource left.unit right.unit degree degreeTwo
    small index
  let sourceBox := Power.Unit.Box.unitRobustBox (nonzero_of_normSq_eq_one left.unit) left.unit
    degree degreeTwo sourceIndex
  let targetBox := Power.Unit.Box.unitRobustBox (nonzero_of_normSq_eq_one right.unit) right.unit
    degree degreeTwo targetIndex
  have bridgeRead : bridge =
      (Rebase.Geometry.unitMoveBridgeState left.unit right.unit degree degreeTwo small index).box.anchor :=
    congrArg (fun values : List Canonical => List.headD values 0) verticesRead
  have middleRead : middle = Rebase.Geometry.unitMoveOverlapPoint left.unit right.unit degree degreeTwo small index :=
    congrArg (fun values : List Canonical => List.headD (List.tail values) 0) verticesRead
  have finishRead : finish = targetBox.anchor :=
    congrArg (fun values : List Canonical => List.headD (List.tail (List.tail values)) 0) verticesRead
  have baseInside : sourceBox.Contains base :=
    Eq.mpr (congrArg sourceBox.Contains baseRead)
      (Vertices.unitMoveLiftBase_inside_sourceRobustBox left.unit right.unit degree degreeTwo index)
  have bridgeInside : sourceBox.Contains bridge :=
    Eq.mpr (congrArg sourceBox.Contains bridgeRead)
      (Vertices.unitMoveBridgeAnchor_inside_sourceRobustBox left.unit right.unit degree degreeTwo small index)
  have middleSource : sourceBox.Contains middle :=
    Eq.mpr (congrArg sourceBox.Contains middleRead)
      (Vertices.unitMoveOverlapPoint_inside_sourceRobustBox left.unit right.unit degree degreeTwo small index)
  have middleTarget : targetBox.Contains middle :=
    Eq.mpr (congrArg targetBox.Contains middleRead)
      (Rebase.Geometry.unitMoveOverlapPoint_inside_targetRobustBox left.unit right.unit degree degreeTwo small index)
  have finishInside : targetBox.Contains finish :=
    Eq.mpr (congrArg targetBox.Contains finishRead) targetBox.contains_anchor
  let first := Segment.Clearance.unitRobustSegmentCoordinatePowerCertificate
    (nonzero_of_normSq_eq_one left.unit) left.unit degree degreeTwo sourceIndex baseInside bridgeInside 0
  let second := Segment.Clearance.unitRobustSegmentCoordinatePowerCertificate
    (nonzero_of_normSq_eq_one left.unit) left.unit degree degreeTwo sourceIndex bridgeInside middleSource 0
  let third := Segment.Clearance.unitRobustSegmentCoordinatePowerCertificate
    (nonzero_of_normSq_eq_one right.unit) right.unit degree degreeTwo targetIndex middleTarget finishInside 0
  exact .consOfClearance first (.consOfClearance second (.consOfClearance third (.nil _ finish)))

end

section

variable {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}

/-- The actual cached anchor is the same original unit-vertex owner anchor at its retained degree occurrence. -/
private theorem anchorRead {vertex : UnitVertex} (saved : UnitVertex.Prepared vertex degree degreeTwo)
    (index : Fin degree.value) :
    (savedAnchor saved index).val = vertex.ownerAnchor degree degreeTwo (frameIndex vertex index) := by
  have same : Fin.cast (robustChamberFrame_degree (nonzero_of_normSq_eq_one vertex.unit)
      vertex.unit degree degreeTwo) (frameIndex vertex index) = index := Fin.ext rfl
  exact (savedAnchor saved index).property.trans
    ((congrArg (fun current =>
      (Power.Unit.Box.unitRobustBox (nonzero_of_normSq_eq_one vertex.unit) vertex.unit degree degreeTwo current).anchor)
      same).symm.trans
        (congrArg Box.anchor (Frame.robustChamberFrame_owner_box
          (nonzero_of_normSq_eq_one vertex.unit) vertex.unit degree degreeTwo (frameIndex vertex index))).symm)

/-- Normalize only the original path's terminal bounded index to the retained power degree. -/
private def canonicalTarget {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
    (index : Fin degree.value) : Fin degree.value :=
  Fin.cast (robustChamberFrame_degree (nonzero_of_normSq_eq_one finish.unit) finish.unit degree degreeTwo)
    (chain.toPath.finalIndex (frameIndex start index))

/-- The retained selection and the original move read the same target frame occurrence. -/
private theorem moveTarget_frame {left right : UnitVertex}
    (source : UnitVertex.Prepared left degree degreeTwo) (target : UnitVertex.Prepared right degree degreeTwo)
    (small : UnitMoveSmall left.unit right.unit degree degreeTwo)
    (edge : Move.Path.Preparation.Prepared left.unit right.unit degree degreeTwo small
      source.frame target.canonical target.frame) (index : Fin degree.value) :
    frameIndex right (moveTarget source target small edge index) =
      (Move.Path.unitSmallMovePath left.unit right.unit degree degreeTwo small).finalIndex
        (frameIndex left index) := by
  apply Fin.ext
  exact (congrArg Fin.val (moveTarget_eq source target small edge index)).trans
    (congrArg Fin.val (Move.Path.unitSmallMovePath_finalIndex_degree
      left.unit right.unit degree degreeTwo small (frameIndex left index))).symm

set_option genInjectivity false in
/-- Exact data and scalar geometry of a lift decoded from the actual original cached stages. -/
private structure LiftData {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
    (sources : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (index : Fin degree.value) where
  /-- The canonical target index reached by the chain. -/
  target : {value : Fin degree.value // value = canonicalTarget chain index}
  /-- The retained source anchor point. -/
  base : {value : Canonical // value = (savedAnchor (startPreparation chain sources terminal) index).val}
  /-- The ordered lifted root vertex list. -/
  vertices : {value : List Canonical // value = chain.liftVertices (frameIndex start index)}
  /-- The paired homotopy and phase formulas along the lifted polygon. -/
  formulas : PProd
    (Comparison.ChainHomotopyFormula (coordinatePositivePower (degree.value - 1))
      coordinatePolynomial base.val vertices.val start.value chain.liftParameterVertices)
    (ChainPhaseFormula coordinatePolynomial base.val vertices.val)

/-- Decode original cached stages structurally, retaining points and computing phase data on those actual values. -/
private def liftData : {start finish : UnitVertex} → (chain : UnitChain degree degreeTwo start finish) →
    (sources : SourcePreparations chain) → (terminal : UnitVertex.Prepared finish degree degreeTwo) →
    (edges : EdgeEntries chain sources terminal) → RootEntries chain sources terminal edges →
      (index : Fin degree.value) → LiftData chain sources terminal index
  | _, _, .nil _, _, terminal, _, _, index =>
      let point := (savedAnchor terminal index).val
      ⟨⟨index, Fin.ext rfl⟩, ⟨point, rfl⟩, ⟨[], rfl⟩, ⟨.nil point _, .nil _ point⟩⟩
  | left, _finish, .cons (middle := middle) small remaining, sources, terminal, edges, roots, index =>
      let next := startPreparation remaining sources.2 terminal
      let points := movePoints sources.1 next small edges.1 roots.1 index
      let headVertices := [points.2.1, points.2.2.1, points.2.2.2]
      let nextIndex := moveTarget sources.1 next small edges.1 index
      let tail := liftData remaining sources.2 terminal edges.2 roots.2 nextIndex
      have baseRead : points.1 = Vertices.unitMoveLiftBase left.unit middle.unit degree degreeTwo
          (frameIndex left index) := savedAnchor_eq_base (right := middle) sources.1 index
      have verticesRead : headVertices = Vertices.unitMoveLiftVertices left.unit middle.unit degree degreeTwo
          small (frameIndex left index) := moveVertices_eq sources.1 next small edges.1 roots.1 index
      have indexRead := moveTarget_frame sources.1 next small edges.1 index
      have targetRead : tail.target.val = canonicalTarget (.cons small remaining) index :=
        tail.target.property.trans (by
          let finishToDegree := Fin.cast (robustChamberFrame_degree
            (nonzero_of_normSq_eq_one _finish.unit) _finish.unit degree degreeTwo)
          have joined := Progressive.Chamber.Path.Basic.ChamberPath.finalIndex_append
            (Move.Path.unitSmallMovePath left.unit middle.unit degree degreeTwo small) remaining.toPath
            (frameIndex left index)
          exact (congrArg (fun current => finishToDegree (remaining.toPath.finalIndex current)) indexRead).trans
            (congrArg finishToDegree joined).symm)
      have fullVertices : headVertices ++ tail.vertices.val =
          (UnitChain.cons small remaining).liftVertices (frameIndex left index) :=
        congrArg₂ List.append verticesRead
          (tail.vertices.property.trans (congrArg remaining.liftVertices indexRead))
      have headHomotopy : Comparison.ChainHomotopyFormula (coordinatePositivePower (degree.value - 1))
          coordinatePolynomial points.1 headVertices left.value [middle.value, middle.value, middle.value] :=
        Eq.mpr (congrArg₂ (fun base vertices => Comparison.ChainHomotopyFormula
          (coordinatePositivePower (degree.value - 1)) coordinatePolynomial base vertices left.value
          [middle.value, middle.value, middle.value]) baseRead verticesRead)
            (Formulas.unitMoveLiftHomotopy left.unit middle.unit degree degreeTwo small (frameIndex left index))
      have tailHomotopy : Comparison.ChainHomotopyFormula (coordinatePositivePower (degree.value - 1))
          coordinatePolynomial points.2.2.2 tail.vertices.val middle.value remaining.liftParameterVertices :=
        Eq.mp (congrArg (fun base => Comparison.ChainHomotopyFormula
          (coordinatePositivePower (degree.value - 1)) coordinatePolynomial base tail.vertices.val middle.value
          remaining.liftParameterVertices) tail.base.property) tail.formulas.1
      let headPhase := phaseAtPoints (left := left) (right := middle) small (frameIndex left index)
        points.1 points.2.1 points.2.2.1 points.2.2.2
        baseRead verticesRead
      let tailPhase : ChainPhaseFormula coordinatePolynomial points.2.2.2 tail.vertices.val :=
        Eq.mp (congrArg (fun base => ChainPhaseFormula coordinatePolynomial base tail.vertices.val)
          tail.base.property) tail.formulas.2
      ⟨⟨tail.target.val, targetRead⟩, ⟨points.1, rfl⟩, ⟨headVertices ++ tail.vertices.val, fullVertices⟩,
        ⟨headHomotopy.append tailHomotopy, headPhase.append tailPhase⟩⟩

end

/-- Original robust owner boxes pay every affine coordinate on the ordered lifted edge spine.

Each move contributes its three original connector occurrences. The first
two use the source robust box and the third uses the target robust box;
the original target-anchor law identifies the source of the remaining path.
-/
private theorem originalCoordinateLower {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    ∀ {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
      (index : (start.frame degree degreeTwo).Index) (edge : Canonical × Canonical),
      List.Mem edge (Polygon.Chain.edges (start.ownerAnchor degree degreeTwo index) (chain.liftVertices index)) →
        ∀ (time : Fraction.Rational), 0 ≤ time ∧ time ≤ 1 →
          (1 / 4 : Fraction.Rational) ≤ normSq (Affine.line edge.1 (edge.2 - edge.1) time)
  | _, _, .nil _, _, _, member, _, _ => nomatch member
  | source, _, .cons (middle := middle) small remaining, index, edge, member, time, inside => by
      let sourceIndex := Rebase.Geometry.unitMoveSourceDegreeIndexFromFrame
        source.unit middle.unit degree degreeTwo index
      let targetIndex := Rebase.Geometry.unitMoveTargetDegreeIndexFromSource
        source.unit middle.unit degree degreeTwo small index
      let base := Vertices.unitMoveLiftBase source.unit middle.unit degree degreeTwo index
      let bridge := (Rebase.Geometry.unitMoveBridgeState
        source.unit middle.unit degree degreeTwo small index).box.anchor
      let overlap := Rebase.Geometry.unitMoveOverlapPoint source.unit middle.unit degree degreeTwo small index
      let target := (Power.Unit.Box.unitRobustBox (nonzero_of_normSq_eq_one middle.unit)
        middle.unit degree degreeTwo targetIndex).anchor
      let nextIndex := (Move.Path.unitSmallMovePath
        source.unit middle.unit degree degreeTwo small).finalIndex index
      have baseInside := Vertices.unitMoveLiftBase_inside_sourceRobustBox
        source.unit middle.unit degree degreeTwo index
      have bridgeInside := Vertices.unitMoveBridgeAnchor_inside_sourceRobustBox
        source.unit middle.unit degree degreeTwo small index
      have overlapSource := Vertices.unitMoveOverlapPoint_inside_sourceRobustBox
        source.unit middle.unit degree degreeTwo small index
      have overlapTarget := Rebase.Geometry.unitMoveOverlapPoint_inside_targetRobustBox
        source.unit middle.unit degree degreeTwo small index
      have targetInside := Vertices.unitMoveTargetAnchor_inside_targetRobustBox
        source.unit middle.unit degree degreeTwo small index
      change List.Mem edge ((base, bridge) :: (bridge, overlap) :: (overlap, target) ::
        Polygon.Chain.edges target (remaining.liftVertices nextIndex)) at member
      cases member with
      | head =>
          exact Segment.Clearance.unitRobustSegment_coordinate_lower
            (nonzero_of_normSq_eq_one source.unit) source.unit degree degreeTwo sourceIndex
            baseInside bridgeInside inside
      | tail _ afterFirst =>
          cases afterFirst with
          | head =>
              exact Segment.Clearance.unitRobustSegment_coordinate_lower
                (nonzero_of_normSq_eq_one source.unit) source.unit degree degreeTwo sourceIndex
                bridgeInside overlapSource inside
          | tail _ afterSecond =>
              cases afterSecond with
              | head =>
                  exact Segment.Clearance.unitRobustSegment_coordinate_lower
                    (nonzero_of_normSq_eq_one middle.unit) middle.unit degree degreeTwo targetIndex
                    overlapTarget targetInside inside
              | tail _ tailMember =>
                  have targetRead : target = middle.ownerAnchor degree degreeTwo nextIndex :=
                    Move.Path.unitMoveTargetAnchor_eq_finalOwnerAnchor
                      source.unit middle.unit degree degreeTwo small index
                  have retainedMember : List.Mem edge (Polygon.Chain.edges
                      (middle.ownerAnchor degree degreeTwo nextIndex) (remaining.liftVertices nextIndex)) :=
                    Eq.mp (congrArg (fun point : Canonical => List.Mem edge
                      (Polygon.Chain.edges point (remaining.liftVertices nextIndex))) targetRead) tailMember
                  exact originalCoordinateLower remaining nextIndex edge retainedMember time inside

namespace Prepared

variable {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
  {start finish : UnitVertex} {chain : UnitChain degree degreeTwo start finish}
  {sources : SourcePreparations chain} {terminal : UnitVertex.Prepared finish degree degreeTwo}

/-- The actual rational reference lift and phase data of one same retained unit-chain preparation.

Its numerical vertices come from the supplied edge/root caches, including
all three connector occurrences per move. Scalar readbacks preserve the
original source and terminal owners; the view adds no new root or path model.
-/
@[expose] def Lift (_saved : UnitChain.Prepared chain sources terminal) (index : Fin degree.value) :=
  (_target : {value : Fin degree.value // value = Fin.cast
    (robustChamberFrame_degree (nonzero_of_normSq_eq_one finish.unit) finish.unit degree degreeTwo)
    (chain.toPath.finalIndex (Fin.cast
      (robustChamberFrame_degree (nonzero_of_normSq_eq_one start.unit) start.unit degree degreeTwo).symm index))}) ×
    (base : {value : Canonical // value =
      ((startPreparation chain sources terminal).robustRoots.get index).owned.1.owner.owner.box.anchor}) ×
      (vertices : {value : List Canonical // value = chain.liftVertices (Fin.cast
        (robustChamberFrame_degree (nonzero_of_normSq_eq_one start.unit) start.unit degree degreeTwo).symm index)}) ×
        PProd
          (Comparison.ChainHomotopyFormula (coordinatePositivePower (degree.value - 1))
            coordinatePolynomial base.val vertices.val start.value chain.liftParameterVertices)
          (ChainPhaseFormula coordinatePolynomial base.val vertices.val)

/-- Construct the cached rational lift from the same saved numerical edge and root stages.

The source and terminal preparation values are retained. Each supplied root
assignment and original target source box is read once per move; only the
actual rational coordinates enter the finite phase computation.
-/
def prepareLift (saved : UnitChain.Prepared chain sources terminal)
    (roots : RootEntries chain sources terminal saved.edges) (index : Fin degree.value) : Lift saved index :=
  let data := liftData chain sources terminal saved.edges roots index
  ⟨data.target, data.base, data.vertices, data.formulas⟩

namespace Lift

variable {saved : UnitChain.Prepared chain sources terminal} {index : Fin degree.value}

/-- Read the original terminal degree occurrence selected by the same cached lift. -/
def target (lifted : Lift saved index) : Fin degree.value := lifted.1.val

/-- The cached scalar target agrees with the original chain action at its original source occurrence. -/
theorem target_eq (lifted : Lift saved index) :
    lifted.target = Fin.cast
      (robustChamberFrame_degree (nonzero_of_normSq_eq_one finish.unit) finish.unit degree degreeTwo)
      (chain.toPath.finalIndex (Fin.cast
        (robustChamberFrame_degree (nonzero_of_normSq_eq_one start.unit) start.unit degree degreeTwo).symm index)) :=
  lifted.1.property

/-- Read the actual source anchor retained before the reference vertices. -/
def base (lifted : Lift saved index) : Canonical := lifted.2.1.val

/-- The lift's source point is the same retained robust-root owner anchor supplied before decoding. -/
theorem base_saved (lifted : Lift saved index) :
    lifted.base = ((startPreparation chain sources terminal).robustRoots.get index).owned.1.owner.owner.box.anchor :=
  lifted.2.1.property

/-- The saved numerical source point is the original source occurrence's owner anchor. -/
theorem base_eq (lifted : Lift saved index) :
    lifted.base = start.ownerAnchor degree degreeTwo (Fin.cast
      (robustChamberFrame_degree (nonzero_of_normSq_eq_one start.unit) start.unit degree degreeTwo).symm index) :=
  lifted.2.1.property.trans (anchorRead (startPreparation chain sources terminal) index)

/-- Read the same ordered actual vertices, including stationary connector occurrences. -/
def vertices (lifted : Lift saved index) : List Canonical := lifted.2.2.1.val

/-- The decoded actual vertices have the original circuit's scalar geometric readback. -/
theorem vertices_eq (lifted : Lift saved index) :
    lifted.vertices = chain.liftVertices
      (Fin.cast (robustChamberFrame_degree (nonzero_of_normSq_eq_one start.unit)
        start.unit degree degreeTwo).symm index) := lifted.2.2.1.property

/-- The actual decoded lift terminates at the same original saved target-owner anchor.

The proof uses scalar vertex and index readbacks. The target coordinate is
read from the supplied terminal preparation, without constructing another
owner, source refinement, endpoint frame or comparison certificate.
-/
theorem endpoint (lifted : Lift saved index) :
    Polygon.Chain.terminal lifted.base lifted.vertices =
      (terminal.robustRoots.get lifted.target).owned.1.owner.owner.box.anchor := by
  have atIndex : frameIndex finish lifted.target = chain.toPath.finalIndex (frameIndex start index) :=
    (congrArg (frameIndex finish) lifted.1.property).trans (Fin.ext rfl)
  exact (congrArg₂ Polygon.Chain.terminal lifted.base_eq lifted.vertices_eq).trans
    ((chain.liftVertices_terminal (frameIndex start index)).trans
      ((congrArg (finish.ownerAnchor degree degreeTwo) atIndex.symm).trans
        (anchorRead terminal lifted.target).symm))

/-- Read the same finite polynomial comparison along the actual cached reference lift. -/
theorem homotopy (lifted : Lift saved index) :
    Comparison.ChainHomotopyFormula (coordinatePositivePower (degree.value - 1)) coordinatePolynomial
      lifted.base lifted.vertices start.value chain.liftParameterVertices := lifted.2.2.2.1

/-- A common nonzero factor compares the same supplied lift's complete cached word.

Exact base and vertex readbacks transport the original chain comparison.
The supplied lift remains the data owner; no root, frame, target anchor or
ordered word is prepared again.
-/
theorem homotopy_mul (lifted : Lift saved index) (factor : Canonical) (nonzero : factor ≠ 0) :
    Comparison.ChainHomotopyFormula
      (gaussianConstant factor * coordinatePositivePower (degree.value - 1))
      (gaussianConstant factor * coordinatePolynomial)
      lifted.base lifted.vertices start.value chain.liftParameterVertices :=
  Eq.mpr (congrArg₂ (fun base vertices => Comparison.ChainHomotopyFormula
    (gaussianConstant factor * coordinatePositivePower (degree.value - 1))
    (gaussianConstant factor * coordinatePolynomial) base vertices start.value chain.liftParameterVertices)
      lifted.base_eq lifted.vertices_eq)
    (chain.liftHomotopy_mul (Fin.cast
      (robustChamberFrame_degree (nonzero_of_normSq_eq_one start.unit) start.unit degree degreeTwo).symm index)
      factor nonzero)

/-- Read the actual reference root path's retained modulo-four phase telescope. -/
def phase (lifted : Lift saved index) : ChainPhaseFormula coordinatePolynomial lifted.base lifted.vertices :=
  lifted.2.2.2.2

/-- The cached open reference winding retains both actual endpoint phases and its computed integer turn count. -/
theorem winding (lifted : Lift saved index) :
    Basic.chainRaw coordinatePolynomial lifted.base lifted.vertices =
      Phase.vertexQuarterPhase coordinatePolynomial (Polygon.Chain.terminal lifted.base lifted.vertices) -
        Phase.vertexQuarterPhase coordinatePolynomial lifted.base + 4 * lifted.phase.turns := lifted.phase.raw_eq

/-- Every original coordinate-power product formula holds on the same retained raw reference vertices.

The two exact readbacks transport the base and complete ordered vertex
list. This concerns polynomial images of the original affine edges; it
makes no identification with chords between separately powered vertices.
-/
theorem product (lifted : Lift saved index) (exponent : Nat) :
    Product.ChainProductFormula (coordinatePositivePower exponent) coordinatePolynomial
      lifted.base lifted.vertices :=
  Eq.mpr (congrArg₂ (fun base vertices =>
    Product.ChainProductFormula (coordinatePositivePower exponent) coordinatePolynomial base vertices)
      lifted.base_eq lifted.vertices_eq)
    (chain.liftProductFormula (Fin.cast
      (robustChamberFrame_degree (nonzero_of_normSq_eq_one start.unit) start.unit degree degreeTwo).symm index)
      exponent)

/-- Successive polynomial powers telescope over the actual reference path with both endpoint corrections retained.

All evaluations concern the same raw affine edges. The open chain keeps
its initial and terminal product corrections, so no closed-path winding
formula or unproved orientation change is substituted for this identity.
-/
theorem power_product_winding (lifted : Lift saved index) (exponent : Nat) :
    Basic.chainRaw (coordinatePositivePower exponent * coordinatePolynomial) lifted.base lifted.vertices =
      Basic.chainRaw (coordinatePositivePower exponent) lifted.base lifted.vertices +
        Basic.chainRaw coordinatePolynomial lifted.base lifted.vertices -
          (vertexProductCorrection2 (coordinatePositivePower exponent) coordinatePolynomial lifted.base : Int) +
          vertexProductCorrection2 (coordinatePositivePower exponent) coordinatePolynomial
            (Polygon.Chain.terminal lifted.base lifted.vertices) :=
  Product.chainRaw_mul_of_formula (coordinatePositivePower exponent) coordinatePolynomial
    lifted.base lifted.vertices (lifted.product exponent)

/-- Every affine coordinate on every actual retained lift edge has the original positive quarter quadrance floor.

Membership identifies an occurrence in the same decoded directed edge
word. The exact base and vertex readbacks preserve that occurrence while
the original robust-segment bounds cover all rational times, including both endpoints.
-/
theorem coordinate_lower (lifted : Lift saved index) (edge : Canonical × Canonical)
    (member : List.Mem edge (Polygon.Chain.edges lifted.base lifted.vertices))
    {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    (1 / 4 : Fraction.Rational) ≤ normSq (Affine.line edge.1 (edge.2 - edge.1) time) := by
  have originalMember : List.Mem edge (Polygon.Chain.edges
      (start.ownerAnchor degree degreeTwo (Fin.cast
        (robustChamberFrame_degree (nonzero_of_normSq_eq_one start.unit) start.unit degree degreeTwo).symm index))
      (chain.liftVertices (Fin.cast
        (robustChamberFrame_degree (nonzero_of_normSq_eq_one start.unit) start.unit degree degreeTwo).symm index))) :=
    Eq.mp (congrArg₂ (fun base vertices => List.Mem edge (Polygon.Chain.edges base vertices))
      lifted.base_eq lifted.vertices_eq) member
  exact originalCoordinateLower chain (Fin.cast
    (robustChamberFrame_degree (nonzero_of_normSq_eq_one start.unit) start.unit degree degreeTwo).symm index)
    edge originalMember time inside

/-- An original retained lift with its cached terminal and complete reversed rational target word.

The exact tuple preserves the same lift parent, selected label and all
ordered occurrences. Its two cached word readings introduce no new root,
frame, endpoint owner or geometric comparison.
-/
@[expose] def Reversed (value : UnitChain.Prepared chain sources terminal) (label : Fin degree.value) : Type _ :=
  (lifted : Lift value label) ×
    (_base : {point : Canonical // point = Polygon.Chain.terminal lifted.base lifted.vertices}) ×
    {vertices : List Canonical // vertices = Polygon.Chain.reverseVertices lifted.base lifted.vertices}

/-- Materialize the terminal and complete reverse word of the same supplied original lift once.

The lift is an actual value argument. Its retained numerical vertices
are read in their existing order, and both resulting word values are
cached before the tuple is returned.
-/
def prepareReversed (lifted : Lift saved index) : Reversed saved index :=
  let base : Canonical := Polygon.Chain.terminal lifted.base lifted.vertices
  let vertices : List Canonical := Polygon.Chain.reverseVertices lifted.base lifted.vertices
  let retainedBase : {value : Canonical // value = Polygon.Chain.terminal lifted.base lifted.vertices} :=
    ⟨base, rfl⟩
  let retainedVertices : {value : List Canonical //
      value = Polygon.Chain.reverseVertices lifted.base lifted.vertices} := ⟨vertices, rfl⟩
  ⟨lifted, retainedBase, retainedVertices⟩

end Lift

end Prepared

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain
