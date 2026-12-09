module

import TestPurelib.Curves.Superelliptic.Grid
import TestPurelib.Curves.Superelliptic.Holes
import TestPurelib.Curves.Superelliptic.Inputs
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.Grid.Frame
import Purelib.Curves.Superelliptic.Branches.Grid.Frame.Overlap
import Purelib.Curves.Superelliptic.Branches.Punctures
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Curves.Superelliptic.Branches.Holes
import Purelib.Curves.Superelliptic.Branches.Holes.Lift
import Purelib.Curves.Superelliptic.Branches.Holes.Lift.Cycle
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Curves.Superelliptic.Branches.ParameterPath
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Directions
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Joins
import Purelib.Curves.Superelliptic.Branches.Mesh.Sewing
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Curves.Superelliptic.Charts.Branch
import Purelib.Curves.Superelliptic.Charts.Branch.Cap
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Derivative.Separation.Basic
import Purelib.Polynomial.Dense.Gaussian.GCD
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Topology.Chain.PathBoundary

/-! # Superelliptic parameterpaths constructions and regression laws -/

namespace TestPurelib.Curves.Superelliptic.Inputs

open Purelib.Riemann.Branches

open Purelib.Curves
open Purelib.Curves.Superelliptic
open Purelib.Curves.Superelliptic.Branches.Neighborhoods (BranchGrid Cap)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.Framed (ChartDomains)

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations (Lift)
open Exteriors.HoleBoundary.Continuations.Lift.Cycle (BranchOverlaps)
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Topology.Chain
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Geometry
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)

section

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric

section ParameterViews

open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace QuinticParameter

/-- The existing retained mesh family of the original quintic fixture. -/
private def Meshes := BranchGrid.LiftedMeshes quintic_framed_grid.bank ⟨3, by decide⟩

variable {prepared : Meshes} {realized : prepared.VertexPreparation}
  {hole : Fin prepared.faces.holes.length}

/-- A cycle on the same original fixture's retained hole lift. -/
private def Cycle (original : QuinticHoleLift prepared realized hole) (base : Fin 3) :=
  original.lift.Cycle base

variable {original : QuinticHoleLift prepared realized hole} {base : Fin 3}

/-- The original branch-overlap owner at its retained cycle and sampling start. -/
private def Overlaps (cycle : Cycle original base) (start : Nat) :=
  BranchOverlaps (domains := quintic_branch_domains) cycle start

variable {cycle : Cycle original base} {start : Nat}

/-- The same original parameter-path family with its unchanged requested accuracy. -/
private def Path (overlaps : Overlaps cycle start) (requested : Fraction.Rational) :=
  ParameterPath overlaps requested

variable {overlaps : Overlaps cycle start} {requested : Fraction.Rational}

/-- Chords retain the actual sampling stage of the supplied original path. -/
private def PathChord (path : Path overlaps requested) :=
  ParameterChord overlaps (ParameterPath.sampling path).stage

/-- Chords retain the actual resampled path of the supplied original interpolation refinement. -/
private def RefinedChord (path : Path overlaps requested) (refinement : ParameterPath.InterpolationRefinement path) :=
  ParameterChord overlaps (ParameterPath.sampling (ParameterPath.InterpolationRefinement.path refinement)).stage

/-- Chords retain the path computed from the same supplied direction preparation. -/
private def DirectionChord (sampling : ParameterSampling overlaps requested)
    (directions : ParameterSampling.DirectionPreparation sampling) :=
  ParameterChord overlaps (ParameterPath.sampling (ParameterSampling.DirectionPreparation.path directions)).stage

/-- Chords retain the same direction preparation's actual seam-refined path. -/
private def SeamChord (sampling : ParameterSampling overlaps requested)
    (directions : ParameterSampling.DirectionPreparation sampling) :=
  ParameterChord overlaps (ParameterPath.sampling (ParameterSampling.DirectionPreparation.path
    (ParameterSampling.DirectionPreparation.refineSeams directions))).stage

end QuinticParameter

namespace QuarticDoubleParameter

/-- The existing retained mesh family of the original quartic double fixture. -/
private def Meshes := BranchGrid.LiftedMeshes quartic_double_framed_grid.bank ⟨2, by decide⟩

variable {prepared : Meshes} {realized : prepared.VertexPreparation}
  {hole : Fin prepared.faces.holes.length}

/-- A cycle on the same original fixture's retained hole lift. -/
private def Cycle (original : QuarticDoubleHoleLift prepared realized hole) (base : Fin 2) :=
  original.lift.Cycle base

variable {original : QuarticDoubleHoleLift prepared realized hole} {base : Fin 2}

/-- The original branch-overlap owner at its retained cycle and sampling start. -/
private def Overlaps (cycle : Cycle original base) (start : Nat) :=
  BranchOverlaps (domains := quartic_double_branch_domains) cycle start

variable {cycle : Cycle original base} {start : Nat}

/-- The same original parameter-path family with its unchanged requested accuracy. -/
private def Path (overlaps : Overlaps cycle start) (requested : Fraction.Rational) :=
  ParameterPath overlaps requested

variable {overlaps : Overlaps cycle start} {requested : Fraction.Rational}

/-- Chords retain the actual sampling stage of the supplied original path. -/
private def PathChord (path : Path overlaps requested) :=
  ParameterChord overlaps (ParameterPath.sampling path).stage

/-- Chords retain the actual resampled path of the supplied original interpolation refinement. -/
private def RefinedChord (path : Path overlaps requested) (refinement : ParameterPath.InterpolationRefinement path) :=
  ParameterChord overlaps (ParameterPath.sampling (ParameterPath.InterpolationRefinement.path refinement)).stage

/-- Chords retain the path computed from the same supplied direction preparation. -/
private def DirectionChord (sampling : ParameterSampling overlaps requested)
    (directions : ParameterSampling.DirectionPreparation sampling) :=
  ParameterChord overlaps (ParameterPath.sampling (ParameterSampling.DirectionPreparation.path directions)).stage

/-- Chords retain the same direction preparation's actual seam-refined path. -/
private def SeamChord (sampling : ParameterSampling overlaps requested)
    (directions : ParameterSampling.DirectionPreparation sampling) :=
  ParameterChord overlaps (ParameterPath.sampling (ParameterSampling.DirectionPreparation.path
    (ParameterSampling.DirectionPreparation.refineSeams directions))).stage

end QuarticDoubleParameter

end ParameterViews

/-- The actual cubic packet constructs its complete parameter path without sampling certificates. -/
private def quintic_hole_packet_parameter_path
    (prepared : QuinticParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) {base : Fin 3}
    {cycle : QuinticParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quintic_branch_domains) cycle start)
    (requested : Fraction.Rational) (positive : 0 < requested) :=
  BranchOverlaps.ParameterPath.ofOverlaps overlaps requested positive

/-- The actual cubic parameter path covers its full dyadic word with complete shared endpoint caches. -/
private theorem quintic_hole_packet_parameter_path_endpoints
    (prepared : QuinticParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) {base : Fin 3}
    {cycle : QuinticParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quintic_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested) :
    path.chords.length = 2 ^ path.sampling.depth ∧
      PathEndpoints Prod.fst Prod.snd path.chords path.first path.last :=
  ⟨path.length, path.endpoints⟩

/-- Every cubic chord stays in its original cap, avoids zero and excludes the entire retained inner cap. -/
private theorem quintic_hole_packet_parameter_chord
    (prepared : QuinticParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) {base : Fin 3}
    {cycle : QuinticParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quintic_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested)
    (chord : overlaps.ParameterChord path.sampling.stage) (member : chord ∈ path.chords)
    (inner : overlaps.InnerCap) (index : Fin cycle.edges.length)
    {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    overlaps.cap.box.Contains (chord.point index time) ∧
      overlaps.parameters.lower / 4 ≤ Gaussian.Norm.Basic.normSq (chord.point index time) ∧
      chord.point index time ≠ 0 ∧ ¬inner.val.box.Contains (chord.point index time) :=
  ⟨chord.inside index inside, path.lower chord member index inside, path.nonzero chord member index inside,
    path.outside_innerCap chord member inner index inside⟩

/-- The cubic chords approximate the actual original programs uniformly at every later sampling stage. -/
private theorem quintic_hole_packet_parameter_path_error
    (prepared : QuinticParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) {base : Fin 3}
    {cycle : QuinticParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quintic_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested)
    (chord : overlaps.ParameterChord path.sampling.stage) (member : chord ∈ path.chords)
    (index : Fin cycle.edges.length) {time chordTime : Fraction.Rational} {inside : 0 ≤ time ∧ time ≤ 1}
    (readings : overlaps.At time inside)
    (between : chord.1.endpoint.parameter ≤ time ∧ time ≤ chord.2.endpoint.parameter)
    (chordInside : 0 ≤ chordTime ∧ chordTime ≤ 1) {stage : Nat} (later : path.sampling.stage ≤ stage) :
    Gaussian.Norm.Basic.normSq (chord.point index chordTime - (readings.overlap index).input.sample stage) <
      requested := path.error chord member index readings between chordInside later

/-- The actual cubic chord computes its quadratic interpolation bound from the same original retained caches. -/
private theorem quintic_hole_packet_parameter_interpolation
    (prepared : QuinticParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) {base : Fin 3}
    {cycle : QuinticParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quintic_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested)
    (chord : overlaps.ParameterChord path.sampling.stage) (member : chord ∈ path.chords)
    (index : Fin cycle.edges.length) {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1)
    (readings : overlaps.At (chord.parameter time) (path.parameter_inside chord member inside)) (stage : Nat) :
    Gaussian.Norm.Basic.normSq (chord.point index time - (readings.overlap index).input.sample stage) ≤
      4 * overlaps.remainderBound index (quarterRadius 1 path.sampling.depth)
        (quarterRadius 1 path.sampling.stage + quarterRadius 1 stage) :=
  path.interpolation_error_bound chord member index inside readings stage

/-- Cubic retained chords satisfy their computed projection budget. -/
private theorem quintic_hole_packet_direction_projection
    (prepared : QuinticParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) {base : Fin 3}
    {cycle : QuinticParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quintic_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested)
    (refinement : path.InterpolationRefinement)
    (chord : overlaps.ParameterChord refinement.path.sampling.stage) (member : chord ∈ refinement.path.chords)
    (index : Fin cycle.edges.length) :
    ((overlaps.cap.neighborhoods.separation (by decide)).margin *
        (Gaussian.Norm.Basic.normSq ((original.boundary.occurrence (cycle.source index).position).key.2 -
          (original.boundary.occurrence (cycle.source index).position).key.1) * quarterRadius 1 path.sampling.depth) /
          path.sampling.lipschitz -
      overlaps.remainderBound index 1 1 * (quarterRadius 1 path.sampling.depth) ^ 2) / 2 ≤
      (chord.2.get index - chord.1.get index).re *
          ((Dense.Gaussian.GCD.derivative quinticCurve.polynomial).eval (chord.1.affine index) *
            (chord.2.affine index - chord.1.affine index) /
              (Dense.Gaussian.GCD.derivative refinement.path.sampling.powerPolynomial).eval (chord.1.get index)).re +
        (chord.2.get index - chord.1.get index).im *
          ((Dense.Gaussian.GCD.derivative quinticCurve.polynomial).eval (chord.1.affine index) *
            (chord.2.affine index - chord.1.affine index) /
              (Dense.Gaussian.GCD.derivative refinement.path.sampling.powerPolynomial).eval
                (chord.1.get index)).im :=
  refinement.chord_projection_lower chord member index

/-- Cubic retained chords point forward whenever their finite width payment holds. -/
private theorem quintic_hole_packet_direction_forward
    (prepared : QuinticParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) {base : Fin 3}
    {cycle : QuinticParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quintic_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested)
    (refinement : path.InterpolationRefinement)
    (chord : overlaps.ParameterChord refinement.path.sampling.stage) (member : chord ∈ refinement.path.chords)
    (index : Fin cycle.edges.length)
    (paid : quarterRadius 1 path.sampling.depth <
      (overlaps.cap.neighborhoods.separation (by decide)).margin *
        Gaussian.Norm.Basic.normSq ((original.boundary.occurrence (cycle.source index).position).key.2 -
          (original.boundary.occurrence (cycle.source index).position).key.1) /
            (path.sampling.lipschitz * overlaps.remainderBound index 1 1)) :
    0 <
      (chord.2.get index - chord.1.get index).re *
          ((Dense.Gaussian.GCD.derivative quinticCurve.polynomial).eval (chord.1.affine index) *
            (chord.2.affine index - chord.1.affine index) /
              (Dense.Gaussian.GCD.derivative refinement.path.sampling.powerPolynomial).eval (chord.1.get index)).re +
        (chord.2.get index - chord.1.get index).im *
          ((Dense.Gaussian.GCD.derivative quinticCurve.polynomial).eval (chord.1.affine index) *
            (chord.2.affine index - chord.1.affine index) /
              (Dense.Gaussian.GCD.derivative refinement.path.sampling.powerPolynomial).eval
                (chord.1.get index)).im :=
  refinement.chord_forward chord member index paid

/-- Cubic original sampling computes both direction and residual requests before any path nodes. -/
private def quintic_hole_packet_direction_preparation
    (prepared : QuinticParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) {base : Fin 3}
    {cycle : QuinticParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quintic_branch_domains) cycle start)
    {requested : Fraction.Rational} (sampling : overlaps.ParameterSampling requested)
    : sampling.DirectionPreparation := sampling.prepareDirections

/-- Cubic original sampling refines seam accuracy before producing any path nodes. -/
private def quintic_hole_packet_seam_refinement
    (prepared : QuinticParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) {base : Fin 3}
    {cycle : QuinticParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quintic_branch_domains) cycle start)
    {requested : Fraction.Rational} (sampling : overlaps.ParameterSampling requested)
    : sampling.DirectionPreparation := sampling.prepareDirections.refineSeams

/-- Cubic original path production consumes the same preparation with fourth-order seam accuracy. -/
private def quintic_hole_packet_seam_path
    (prepared : QuinticParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) {base : Fin 3}
    {cycle : QuinticParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quintic_branch_domains) cycle start)
    {requested : Fraction.Rational} (sampling : overlaps.ParameterSampling requested)
    : overlaps.ParameterPath requested :=
  let directions := sampling.prepareDirections
  directions.refineSeams.path

/-- Cubic actual adjacent packet rows meet exactly at their common retained outgoing vertex after joining. -/
private theorem quintic_hole_packet_seam_join_geometry
    (prepared : QuinticParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) {base : Fin 3}
    {cycle : QuinticParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quintic_branch_domains) cycle start)
    {requested : Fraction.Rational} (sampling : overlaps.ParameterSampling requested)
    (directions : sampling.DirectionPreparation)
    (incoming outgoing : overlaps.ParameterChord directions.refineSeams.path.sampling.stage)
    (before after : List (overlaps.ParameterChord directions.refineSeams.path.sampling.stage))
    (incomingWord : directions.refineSeams.path.chords = before ++ [incoming])
    (outgoingWord : directions.refineSeams.path.chords = outgoing :: after) (index : Fin cycle.edges.length)
    {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    Rational.Affine.line (incoming.1.get index)
        (directions.refineSeams.path.first.get (overlaps.next index) - incoming.1.get index) firstTime =
      outgoing.point (overlaps.next index) lastTime ↔ firstTime = 1 ∧ lastTime = 0 :=
  directions.join_point_eq_iff incoming outgoing before after incomingWord outgoingWord index firstUnit lastUnit

/-- Cubic refined seams pay fourth-order accuracy on the actual retained endpoint observations. -/
private theorem quintic_hole_packet_seam_accuracy
    (prepared : QuinticParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) {base : Fin 3}
    {cycle : QuinticParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quintic_branch_domains) cycle start)
    {requested : Fraction.Rational} (sampling : overlaps.ParameterSampling requested)
    (directions : sampling.DirectionPreparation) (index : Fin cycle.edges.length) :
    Gaussian.Norm.Basic.normSq
      (directions.refineSeams.path.last.get index -
        directions.refineSeams.path.first.get (overlaps.next index)) <
          (quarterRadius 1 directions.refineSeams.path.sampling.depth) ^ 2 :=
  directions.refineSeams_close index

/-- Cubic seam refinement keeps the complete prepared sampling value and original row receipt. -/
private theorem quintic_hole_packet_seam_caches
    (prepared : QuinticParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) {base : Fin 3}
    {cycle : QuinticParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quintic_branch_domains) cycle start)
    {requested : Fraction.Rational} (sampling : overlaps.ParameterSampling requested)
    (directions : sampling.DirectionPreparation) (index : Fin cycle.edges.length) :
    directions.refineSeams.sampling = directions.sampling ∧
      directions.refineSeams.entry index = directions.entry index :=
  ⟨directions.refineSeams_sampling, directions.refineSeams_entry index⟩

/-- Cubic path production consumes the same internally prepared direction and residual plan. -/
private def quintic_hole_packet_direction_path
    (prepared : QuinticParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) {base : Fin 3}
    {cycle : QuinticParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quintic_branch_domains) cycle start)
    {requested : Fraction.Rational} (sampling : overlaps.ParameterSampling requested)
    : overlaps.ParameterPath requested :=
  let directions := sampling.prepareDirections
  directions.path

/-- Cubic computed paths point forward without a caller-supplied width or residual certificate. -/
private theorem quintic_hole_packet_direction_automatic
    (prepared : QuinticParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) {base : Fin 3}
    {cycle : QuinticParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quintic_branch_domains) cycle start)
    {requested : Fraction.Rational} (sampling : overlaps.ParameterSampling requested)
    (directions : sampling.DirectionPreparation)
    (chord : overlaps.ParameterChord directions.path.sampling.stage) (member : chord ∈ directions.path.chords)
    (index : Fin cycle.edges.length) :
    0 <
      (chord.2.get index - chord.1.get index).re *
          ((Dense.Gaussian.GCD.derivative quinticCurve.polynomial).eval (chord.1.affine index) *
            (chord.2.affine index - chord.1.affine index) /
              (Dense.Gaussian.GCD.derivative directions.path.sampling.powerPolynomial).eval (chord.1.get index)).re +
        (chord.2.get index - chord.1.get index).im *
          ((Dense.Gaussian.GCD.derivative quinticCurve.polynomial).eval (chord.1.affine index) *
            (chord.2.affine index - chord.1.affine index) /
              (Dense.Gaussian.GCD.derivative directions.path.sampling.powerPolynomial).eval
                (chord.1.get index)).im :=
  directions.chord_forward chord member index

/-- Cubic actual consecutive chord entries have positive dot product from their retained word incidence. -/
private theorem quintic_hole_packet_direction_consecutive
    (prepared : QuinticParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) {base : Fin 3}
    {cycle : QuinticParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quintic_branch_domains) cycle start)
    {requested : Fraction.Rational} (sampling : overlaps.ParameterSampling requested)
    (directions : sampling.DirectionPreparation)
    (first second : overlaps.ParameterChord directions.path.sampling.stage)
    (before after : List (overlaps.ParameterChord directions.path.sampling.stage))
    (word : directions.path.chords = before ++ first :: second :: after) (index : Fin cycle.edges.length) :
    0 < (first.2.get index - first.1.get index).re * (second.2.get index - second.1.get index).re +
      (first.2.get index - first.1.get index).im * (second.2.get index - second.1.get index).im :=
  directions.consecutive_forward first second before after word index

/-- Cubic constructed chords pay a quadratic curve-equation residual along their complete unit intervals. -/
private theorem quintic_hole_packet_chord_residual
    (prepared : QuinticParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) {base : Fin 3}
    {cycle : QuinticParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quintic_branch_domains) cycle start)
    {requested : Fraction.Rational} (sampling : overlaps.ParameterSampling requested)
    (directions : sampling.DirectionPreparation)
    (chord : overlaps.ParameterChord directions.path.sampling.stage) (member : chord ∈ directions.path.chords)
    (index : Fin cycle.edges.length) {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    Gaussian.Norm.Basic.normSq
      (quinticCurve.polynomial.eval
          (Rational.Affine.line (chord.1.affine index) (chord.2.affine index - chord.1.affine index) time) -
        chord.point index time ^ 3) ≤
      (overlaps.remainderBound index 1 1 * (quarterRadius 1 directions.path.sampling.depth) ^ 2) / 2 :=
  directions.chord_residual_bound chord member index inside

/-- Cubic nonneighbor entries of the retained chord word have disjoint complete parameter segments. -/
private theorem quintic_hole_packet_nonadjacent_chords
    (prepared : QuinticParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) {base : Fin 3}
    {cycle : QuinticParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quintic_branch_domains) cycle start)
    {requested : Fraction.Rational} (sampling : overlaps.ParameterSampling requested)
    (directions : sampling.DirectionPreparation)
    (first skipped last : overlaps.ParameterChord directions.path.sampling.stage)
    (before between after : List (overlaps.ParameterChord directions.path.sampling.stage))
    (word : directions.path.chords = before ++ first :: (between ++ skipped :: last :: after))
    (index : Fin cycle.edges.length) {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    first.point index firstTime ≠ last.point index lastTime :=
  directions.nonadjacent_chords_ne first skipped last before between after word index firstUnit lastUnit

/-- Cubic constructed chord maps are injective on their actual retained rational parameters. -/
private theorem quintic_hole_packet_chord_injective
    (prepared : QuinticParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) {base : Fin 3}
    {cycle : QuinticParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quintic_branch_domains) cycle start)
    {requested : Fraction.Rational} (sampling : overlaps.ParameterSampling requested)
    (directions : sampling.DirectionPreparation)
    (chord : overlaps.ParameterChord directions.path.sampling.stage) (member : chord ∈ directions.path.chords)
    (index : Fin cycle.edges.length) : Function.Injective (chord.point index) :=
  directions.chord_injective chord member index

/-- Cubic actual adjacent chord entries meet exactly at their same complete shared endpoint. -/
private theorem quintic_hole_packet_adjacent_chords
    (prepared : QuinticParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) {base : Fin 3}
    {cycle : QuinticParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quintic_branch_domains) cycle start)
    {requested : Fraction.Rational} (sampling : overlaps.ParameterSampling requested)
    (directions : sampling.DirectionPreparation)
    (first second : overlaps.ParameterChord directions.path.sampling.stage)
    (before after : List (overlaps.ParameterChord directions.path.sampling.stage))
    (word : directions.path.chords = before ++ first :: second :: after) (index : Fin cycle.edges.length)
    {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    first.point index firstTime = second.point index lastTime ↔ firstTime = 1 ∧ lastTime = 0 :=
  directions.consecutive_point_eq_iff first second before after word index firstUnit lastUnit

/-- Cubic direction preparation preserves its original power polynomial, cap multiplier and complete entries. -/
private theorem quintic_hole_packet_direction_caches
    (prepared : QuinticParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) {base : Fin 3}
    {cycle : QuinticParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quintic_branch_domains) cycle start)
    {requested : Fraction.Rational} (sampling : overlaps.ParameterSampling requested)
    (directions : sampling.DirectionPreparation) (position : Fin original.boundary.keys.length) :
    directions.path.sampling.powerPolynomial = sampling.powerPolynomial ∧
      directions.path.sampling.lipschitz = sampling.lipschitz ∧
      HEq (directions.path.sampling.get position) (sampling.get position) :=
  ⟨directions.path_powerPolynomial, directions.path_lipschitz, directions.path_get position⟩

/-- Cubic cached observations use the same retained derivative margin and power multiplier. -/
private theorem quintic_hole_packet_derivative_bounds
    (prepared : QuinticParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) {base : Fin 3}
    {cycle : QuinticParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quintic_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested)
    (index : Fin cycle.edges.length) :
    (overlaps.cap.neighborhoods.separation (by decide)).margin ≤ Gaussian.Norm.Basic.normSq
        ((Dense.Gaussian.GCD.derivative quinticCurve.polynomial).eval (path.first.affine index)) ∧
      Gaussian.Norm.Basic.normSq
        ((Dense.Gaussian.GCD.derivative path.sampling.powerPolynomial).eval (path.first.get index)) ≤
          path.sampling.lipschitz :=
  ⟨path.first.affine_derivative_lower index, path.first.power_derivative_upper path.sampling index⟩

/-- The actual cubic path computes and retains its fourth-order request and shared-node resampling internally. -/
private def quintic_hole_packet_interpolation_refinement
    (prepared : QuinticParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) {base : Fin 3}
    {cycle : QuinticParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quintic_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested)
    : path.InterpolationRefinement := path.refineInterpolation

/-- The actual retained cubic refinement pays the fourth-order interpolation bound without supplied analytic data. -/
private theorem quintic_hole_packet_interpolation_refinement_error
    (prepared : QuinticParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) {base : Fin 3}
    {cycle : QuinticParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quintic_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested)
    (refinement : path.InterpolationRefinement)
    (chord : overlaps.ParameterChord refinement.path.sampling.stage) (member : chord ∈ refinement.path.chords)
    (index : Fin cycle.edges.length) {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1)
    (readings : overlaps.At (chord.parameter time) (refinement.path.parameter_inside chord member inside))
    {stage : Nat} (later : refinement.path.sampling.stage ≤ stage) :
    Gaussian.Norm.Basic.normSq (chord.point index time - (readings.overlap index).input.sample stage) ≤
      4 * overlaps.remainderBound index (quarterRadius 1 path.sampling.depth)
        ((quarterRadius 1 path.sampling.depth) ^ 2) :=
  refinement.interpolation_error_bound chord member index inside readings later

/-- The cubic resampler preserves both complete original program banks, the whole ordered point word and seam bank. -/
private theorem quintic_hole_packet_resample_caches
    (prepared : QuinticParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuinticHoleLift prepared realized hole) {base : Fin 3}
    {cycle : QuinticParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quintic_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested)
    (floor : Nat) :
    (path.resample floor).sources = path.sources ∧ (path.resample floor).targets = path.targets ∧
      HEq (path.resample floor).chords
        (path.chords.map fun chord => (chord.1.resample (path.sampling.withStageFloor floor).stage,
          chord.2.resample (path.sampling.withStageFloor floor).stage)) ∧
      HEq (path.resample floor).seams path.seams :=
  ⟨path.resample_sources floor, path.resample_targets floor, path.resample_chords floor, path.resample_seams floor⟩

/-- The actual double-cover packet constructs its complete parameter path without sampling certificates. -/
private def quartic_double_hole_packet_parameter_path
    (prepared : QuarticDoubleParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : QuarticDoubleParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    (requested : Fraction.Rational) (positive : 0 < requested) :=
  BranchOverlaps.ParameterPath.ofOverlaps overlaps requested positive

/-- The actual double-cover parameter path covers its full dyadic word with complete shared endpoint caches. -/
private theorem quartic_double_hole_packet_parameter_path_endpoints
    (prepared : QuarticDoubleParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : QuarticDoubleParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested) :
    path.chords.length = 2 ^ path.sampling.depth ∧
      PathEndpoints Prod.fst Prod.snd path.chords path.first path.last :=
  ⟨path.length, path.endpoints⟩

/-- Every double-cover chord stays in its original cap, avoids zero and excludes the entire retained inner cap. -/
private theorem quartic_double_hole_packet_parameter_chord
    (prepared : QuarticDoubleParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : QuarticDoubleParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested)
    (chord : overlaps.ParameterChord path.sampling.stage) (member : chord ∈ path.chords)
    (inner : overlaps.InnerCap) (index : Fin cycle.edges.length)
    {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    overlaps.cap.box.Contains (chord.point index time) ∧
      overlaps.parameters.lower / 4 ≤ Gaussian.Norm.Basic.normSq (chord.point index time) ∧
      chord.point index time ≠ 0 ∧ ¬inner.val.box.Contains (chord.point index time) :=
  ⟨chord.inside index inside, path.lower chord member index inside, path.nonzero chord member index inside,
    path.outside_innerCap chord member inner index inside⟩

/-- The double-cover chords approximate the actual original programs uniformly at every later sampling stage. -/
private theorem quartic_double_hole_packet_parameter_path_error
    (prepared : QuarticDoubleParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : QuarticDoubleParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested)
    (chord : overlaps.ParameterChord path.sampling.stage) (member : chord ∈ path.chords)
    (index : Fin cycle.edges.length) {time chordTime : Fraction.Rational} {inside : 0 ≤ time ∧ time ≤ 1}
    (readings : overlaps.At time inside)
    (between : chord.1.endpoint.parameter ≤ time ∧ time ≤ chord.2.endpoint.parameter)
    (chordInside : 0 ≤ chordTime ∧ chordTime ≤ 1) {stage : Nat} (later : path.sampling.stage ≤ stage) :
    Gaussian.Norm.Basic.normSq (chord.point index chordTime - (readings.overlap index).input.sample stage) <
      requested := path.error chord member index readings between chordInside later

/-- The actual double-cover chord computes its quadratic interpolation bound from the same original retained caches. -/
private theorem quartic_double_hole_packet_parameter_interpolation
    (prepared : QuarticDoubleParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : QuarticDoubleParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested)
    (chord : overlaps.ParameterChord path.sampling.stage) (member : chord ∈ path.chords)
    (index : Fin cycle.edges.length) {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1)
    (readings : overlaps.At (chord.parameter time) (path.parameter_inside chord member inside)) (stage : Nat) :
    Gaussian.Norm.Basic.normSq (chord.point index time - (readings.overlap index).input.sample stage) ≤
      4 * overlaps.remainderBound index (quarterRadius 1 path.sampling.depth)
        (quarterRadius 1 path.sampling.stage + quarterRadius 1 stage) :=
  path.interpolation_error_bound chord member index inside readings stage

/-- Double-cover retained chords satisfy their computed projection budget. -/
private theorem quartic_double_hole_packet_direction_projection
    (prepared : QuarticDoubleParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : QuarticDoubleParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested)
    (refinement : path.InterpolationRefinement)
    (chord : overlaps.ParameterChord refinement.path.sampling.stage) (member : chord ∈ refinement.path.chords)
    (index : Fin cycle.edges.length) :
    ((overlaps.cap.neighborhoods.separation (by decide)).margin *
        (Gaussian.Norm.Basic.normSq ((original.boundary.occurrence (cycle.source index).position).key.2 -
          (original.boundary.occurrence (cycle.source index).position).key.1) * quarterRadius 1 path.sampling.depth) /
          path.sampling.lipschitz -
      overlaps.remainderBound index 1 1 * (quarterRadius 1 path.sampling.depth) ^ 2) / 2 ≤
      (chord.2.get index - chord.1.get index).re *
          ((Dense.Gaussian.GCD.derivative quarticDoubleCurve.polynomial).eval (chord.1.affine index) *
            (chord.2.affine index - chord.1.affine index) /
              (Dense.Gaussian.GCD.derivative refinement.path.sampling.powerPolynomial).eval (chord.1.get index)).re +
        (chord.2.get index - chord.1.get index).im *
          ((Dense.Gaussian.GCD.derivative quarticDoubleCurve.polynomial).eval (chord.1.affine index) *
            (chord.2.affine index - chord.1.affine index) /
              (Dense.Gaussian.GCD.derivative refinement.path.sampling.powerPolynomial).eval
                (chord.1.get index)).im :=
  refinement.chord_projection_lower chord member index

/-- Double-cover retained chords point forward whenever their finite width payment holds. -/
private theorem quartic_double_hole_packet_direction_forward
    (prepared : QuarticDoubleParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : QuarticDoubleParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested)
    (refinement : path.InterpolationRefinement)
    (chord : overlaps.ParameterChord refinement.path.sampling.stage) (member : chord ∈ refinement.path.chords)
    (index : Fin cycle.edges.length)
    (paid : quarterRadius 1 path.sampling.depth <
      (overlaps.cap.neighborhoods.separation (by decide)).margin *
        Gaussian.Norm.Basic.normSq ((original.boundary.occurrence (cycle.source index).position).key.2 -
          (original.boundary.occurrence (cycle.source index).position).key.1) /
            (path.sampling.lipschitz * overlaps.remainderBound index 1 1)) :
    0 <
      (chord.2.get index - chord.1.get index).re *
          ((Dense.Gaussian.GCD.derivative quarticDoubleCurve.polynomial).eval (chord.1.affine index) *
            (chord.2.affine index - chord.1.affine index) /
              (Dense.Gaussian.GCD.derivative refinement.path.sampling.powerPolynomial).eval (chord.1.get index)).re +
        (chord.2.get index - chord.1.get index).im *
          ((Dense.Gaussian.GCD.derivative quarticDoubleCurve.polynomial).eval (chord.1.affine index) *
            (chord.2.affine index - chord.1.affine index) /
              (Dense.Gaussian.GCD.derivative refinement.path.sampling.powerPolynomial).eval
                (chord.1.get index)).im :=
  refinement.chord_forward chord member index paid

/-- Double-cover original sampling computes both direction and residual requests before any path nodes. -/
private def quartic_double_hole_packet_direction_preparation
    (prepared : QuarticDoubleParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : QuarticDoubleParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (sampling : overlaps.ParameterSampling requested)
    : sampling.DirectionPreparation := sampling.prepareDirections

/-- Double-cover original sampling refines seam accuracy before producing any path nodes. -/
private def quartic_double_hole_packet_seam_refinement
    (prepared : QuarticDoubleParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : QuarticDoubleParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (sampling : overlaps.ParameterSampling requested)
    : sampling.DirectionPreparation := sampling.prepareDirections.refineSeams

/-- Double-cover original path production consumes the same preparation with fourth-order seam accuracy. -/
private def quartic_double_hole_packet_seam_path
    (prepared : QuarticDoubleParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : QuarticDoubleParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (sampling : overlaps.ParameterSampling requested)
    : overlaps.ParameterPath requested :=
  let directions := sampling.prepareDirections
  directions.refineSeams.path

/-- Double-cover actual adjacent packet rows meet exactly at their common retained outgoing vertex after joining. -/
private theorem quartic_double_hole_packet_seam_join_geometry
    (prepared : QuarticDoubleParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : QuarticDoubleParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (sampling : overlaps.ParameterSampling requested)
    (directions : sampling.DirectionPreparation)
    (incoming outgoing : overlaps.ParameterChord directions.refineSeams.path.sampling.stage)
    (before after : List (overlaps.ParameterChord directions.refineSeams.path.sampling.stage))
    (incomingWord : directions.refineSeams.path.chords = before ++ [incoming])
    (outgoingWord : directions.refineSeams.path.chords = outgoing :: after) (index : Fin cycle.edges.length)
    {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    Rational.Affine.line (incoming.1.get index)
        (directions.refineSeams.path.first.get (overlaps.next index) - incoming.1.get index) firstTime =
      outgoing.point (overlaps.next index) lastTime ↔ firstTime = 1 ∧ lastTime = 0 :=
  directions.join_point_eq_iff incoming outgoing before after incomingWord outgoingWord index firstUnit lastUnit

/-- Double-cover refined seams pay fourth-order accuracy on the actual retained endpoint observations. -/
private theorem quartic_double_hole_packet_seam_accuracy
    (prepared : QuarticDoubleParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : QuarticDoubleParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (sampling : overlaps.ParameterSampling requested)
    (directions : sampling.DirectionPreparation) (index : Fin cycle.edges.length) :
    Gaussian.Norm.Basic.normSq
      (directions.refineSeams.path.last.get index -
        directions.refineSeams.path.first.get (overlaps.next index)) <
          (quarterRadius 1 directions.refineSeams.path.sampling.depth) ^ 2 :=
  directions.refineSeams_close index

/-- Double-cover seam refinement keeps the complete prepared sampling value and original row receipt. -/
private theorem quartic_double_hole_packet_seam_caches
    (prepared : QuarticDoubleParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : QuarticDoubleParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (sampling : overlaps.ParameterSampling requested)
    (directions : sampling.DirectionPreparation) (index : Fin cycle.edges.length) :
    directions.refineSeams.sampling = directions.sampling ∧
      directions.refineSeams.entry index = directions.entry index :=
  ⟨directions.refineSeams_sampling, directions.refineSeams_entry index⟩

/-- Double-cover path production consumes the same internally prepared direction and residual plan. -/
private def quartic_double_hole_packet_direction_path
    (prepared : QuarticDoubleParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : QuarticDoubleParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (sampling : overlaps.ParameterSampling requested)
    : overlaps.ParameterPath requested :=
  let directions := sampling.prepareDirections
  directions.path

/-- Double-cover computed paths point forward without a caller-supplied width or residual certificate. -/
private theorem quartic_double_hole_packet_direction_automatic
    (prepared : QuarticDoubleParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : QuarticDoubleParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (sampling : overlaps.ParameterSampling requested)
    (directions : sampling.DirectionPreparation)
    (chord : overlaps.ParameterChord directions.path.sampling.stage) (member : chord ∈ directions.path.chords)
    (index : Fin cycle.edges.length) :
    0 <
      (chord.2.get index - chord.1.get index).re *
          ((Dense.Gaussian.GCD.derivative quarticDoubleCurve.polynomial).eval (chord.1.affine index) *
            (chord.2.affine index - chord.1.affine index) /
              (Dense.Gaussian.GCD.derivative directions.path.sampling.powerPolynomial).eval (chord.1.get index)).re +
        (chord.2.get index - chord.1.get index).im *
          ((Dense.Gaussian.GCD.derivative quarticDoubleCurve.polynomial).eval (chord.1.affine index) *
            (chord.2.affine index - chord.1.affine index) /
              (Dense.Gaussian.GCD.derivative directions.path.sampling.powerPolynomial).eval
                (chord.1.get index)).im :=
  directions.chord_forward chord member index

/-- Double-cover actual consecutive chord entries have positive dot product from their retained word incidence. -/
private theorem quartic_double_hole_packet_direction_consecutive
    (prepared : QuarticDoubleParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : QuarticDoubleParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (sampling : overlaps.ParameterSampling requested)
    (directions : sampling.DirectionPreparation)
    (first second : overlaps.ParameterChord directions.path.sampling.stage)
    (before after : List (overlaps.ParameterChord directions.path.sampling.stage))
    (word : directions.path.chords = before ++ first :: second :: after) (index : Fin cycle.edges.length) :
    0 < (first.2.get index - first.1.get index).re * (second.2.get index - second.1.get index).re +
      (first.2.get index - first.1.get index).im * (second.2.get index - second.1.get index).im :=
  directions.consecutive_forward first second before after word index

/-- Double-cover constructed chords pay a quadratic curve-equation residual along their complete unit intervals. -/
private theorem quartic_double_hole_packet_chord_residual
    (prepared : QuarticDoubleParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : QuarticDoubleParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (sampling : overlaps.ParameterSampling requested)
    (directions : sampling.DirectionPreparation)
    (chord : overlaps.ParameterChord directions.path.sampling.stage) (member : chord ∈ directions.path.chords)
    (index : Fin cycle.edges.length) {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    Gaussian.Norm.Basic.normSq
      (quarticDoubleCurve.polynomial.eval
          (Rational.Affine.line (chord.1.affine index) (chord.2.affine index - chord.1.affine index) time) -
        chord.point index time ^ 2) ≤
      (overlaps.remainderBound index 1 1 * (quarterRadius 1 directions.path.sampling.depth) ^ 2) / 2 :=
  directions.chord_residual_bound chord member index inside

/-- Double-cover nonneighbor entries of the retained chord word have disjoint complete parameter segments. -/
private theorem quartic_double_hole_packet_nonadjacent_chords
    (prepared : QuarticDoubleParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : QuarticDoubleParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (sampling : overlaps.ParameterSampling requested)
    (directions : sampling.DirectionPreparation)
    (first skipped last : overlaps.ParameterChord directions.path.sampling.stage)
    (before between after : List (overlaps.ParameterChord directions.path.sampling.stage))
    (word : directions.path.chords = before ++ first :: (between ++ skipped :: last :: after))
    (index : Fin cycle.edges.length) {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    first.point index firstTime ≠ last.point index lastTime :=
  directions.nonadjacent_chords_ne first skipped last before between after word index firstUnit lastUnit

/-- Double-cover constructed chord maps are injective on their actual retained rational parameters. -/
private theorem quartic_double_hole_packet_chord_injective
    (prepared : QuarticDoubleParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : QuarticDoubleParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (sampling : overlaps.ParameterSampling requested)
    (directions : sampling.DirectionPreparation)
    (chord : overlaps.ParameterChord directions.path.sampling.stage) (member : chord ∈ directions.path.chords)
    (index : Fin cycle.edges.length) : Function.Injective (chord.point index) :=
  directions.chord_injective chord member index

/-- Double-cover actual adjacent chord entries meet exactly at their same complete shared endpoint. -/
private theorem quartic_double_hole_packet_adjacent_chords
    (prepared : QuarticDoubleParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : QuarticDoubleParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (sampling : overlaps.ParameterSampling requested)
    (directions : sampling.DirectionPreparation)
    (first second : overlaps.ParameterChord directions.path.sampling.stage)
    (before after : List (overlaps.ParameterChord directions.path.sampling.stage))
    (word : directions.path.chords = before ++ first :: second :: after) (index : Fin cycle.edges.length)
    {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    first.point index firstTime = second.point index lastTime ↔ firstTime = 1 ∧ lastTime = 0 :=
  directions.consecutive_point_eq_iff first second before after word index firstUnit lastUnit

/-- Double-cover direction preparation preserves its original power polynomial, cap multiplier and complete entries. -/
private theorem quartic_double_hole_packet_direction_caches
    (prepared : QuarticDoubleParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : QuarticDoubleParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (sampling : overlaps.ParameterSampling requested)
    (directions : sampling.DirectionPreparation) (position : Fin original.boundary.keys.length) :
    directions.path.sampling.powerPolynomial = sampling.powerPolynomial ∧
      directions.path.sampling.lipschitz = sampling.lipschitz ∧
      HEq (directions.path.sampling.get position) (sampling.get position) :=
  ⟨directions.path_powerPolynomial, directions.path_lipschitz, directions.path_get position⟩

/-- Double-cover cached observations use the same retained derivative margin and power multiplier. -/
private theorem quartic_double_hole_packet_derivative_bounds
    (prepared : QuarticDoubleParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : QuarticDoubleParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested)
    (index : Fin cycle.edges.length) :
    (overlaps.cap.neighborhoods.separation (by decide)).margin ≤ Gaussian.Norm.Basic.normSq
        ((Dense.Gaussian.GCD.derivative quarticDoubleCurve.polynomial).eval (path.first.affine index)) ∧
      Gaussian.Norm.Basic.normSq
        ((Dense.Gaussian.GCD.derivative path.sampling.powerPolynomial).eval (path.first.get index)) ≤
          path.sampling.lipschitz :=
  ⟨path.first.affine_derivative_lower index, path.first.power_derivative_upper path.sampling index⟩

/-- The actual double-cover path computes and retains its fourth-order request and shared-node resampling internally. -/
private def quartic_double_hole_packet_interpolation_refinement
    (prepared : QuarticDoubleParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : QuarticDoubleParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested)
    : path.InterpolationRefinement := path.refineInterpolation

/-- The retained double-cover refinement pays its fourth-order interpolation budget internally. -/
private theorem quartic_double_hole_packet_interpolation_refinement_error
    (prepared : QuarticDoubleParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : QuarticDoubleParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested)
    (refinement : path.InterpolationRefinement)
    (chord : overlaps.ParameterChord refinement.path.sampling.stage) (member : chord ∈ refinement.path.chords)
    (index : Fin cycle.edges.length) {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1)
    (readings : overlaps.At (chord.parameter time) (refinement.path.parameter_inside chord member inside))
    {stage : Nat} (later : refinement.path.sampling.stage ≤ stage) :
    Gaussian.Norm.Basic.normSq (chord.point index time - (readings.overlap index).input.sample stage) ≤
      4 * overlaps.remainderBound index (quarterRadius 1 path.sampling.depth)
        ((quarterRadius 1 path.sampling.depth) ^ 2) :=
  refinement.interpolation_error_bound chord member index inside readings later

/-- Double-cover resampling preserves the full program banks, ordered point word and seam bank. -/
private theorem quartic_double_hole_packet_resample_caches
    (prepared : QuarticDoubleParameter.Meshes)
    (realized : prepared.VertexPreparation) (hole : Fin prepared.faces.holes.length)
    (original : QuarticDoubleHoleLift prepared realized hole) {base : Fin 2}
    {cycle : QuarticDoubleParameter.Cycle original base} {start : Nat}
    (overlaps : BranchOverlaps (domains := quartic_double_branch_domains) cycle start)
    {requested : Fraction.Rational} (path : overlaps.ParameterPath requested)
    (floor : Nat) :
    (path.resample floor).sources = path.sources ∧ (path.resample floor).targets = path.targets ∧
      HEq (path.resample floor).chords
        (path.chords.map fun chord => (chord.1.resample (path.sampling.withStageFloor floor).stage,
          chord.2.resample (path.sampling.withStageFloor floor).stage)) ∧
      HEq (path.resample floor).seams path.seams :=
  ⟨path.resample_sources floor, path.resample_targets floor, path.resample_chords floor, path.resample_seams floor⟩

end

end TestPurelib.Curves.Superelliptic.Inputs
