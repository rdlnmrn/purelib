module

public import Purelib.Curves.Superelliptic.Branches.BoundaryCurve
public import Purelib.Curves.Superelliptic.Branches.ParameterPath.Directions
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Directions.Curve
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# One retained direction request for the original full-chord endpoint banks

The same computed residual receipt pays every original chord's dyadic
width. All directional comparisons consume the actual saved endpoint
programs at independent later stages, with their original affine owners.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Framed (ChartDomains)

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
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
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.BoundaryCurve.EndpointBank

variable {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start} {path : ParameterPath overlaps requested}

/-- Every saved full-chord pair points strictly forward after the same original residual request.

The two endpoint banks remain the actual original input programs. Their
independent later samples have positive dot product with the original
curve derivative quotient based at the target sample, for every retained
joined occurrence and its original signed affine edge.
-/
@[expose] def Forward (polygon : Polygon path) (bank : EndpointBank polygon)
    (request : Search.Selection 1 path.sampling.stage ((quarterRadius 1 path.sampling.depth) ^ 2 / 2)) : Prop :=
  ∀ index : Fin polygon.joinedReadings.length, ∀ {firstStage lastStage : Nat},
    request.stage ≤ firstStage → request.stage ≤ lastStage →
      let actual := ((bank.source index).readings.overlap (row polygon index)).input.sample firstStage
      let target := ((bank.target index).readings.overlap (row polygon index)).input.sample lastStage
      let displacement := actual - target
      let linear := (Dense.Gaussian.GCD.derivative curve.polynomial).eval
        ((boundary.occurrence (cycle.source (row polygon index)).position).point (parameter polygon index 1)) *
        ((boundary.occurrence (cycle.source (row polygon index)).position).point (parameter polygon index 0) -
          (boundary.occurrence (cycle.source (row polygon index)).position).point (parameter polygon index 1)) /
            (Dense.Gaussian.GCD.derivative path.sampling.powerPolynomial).eval target
      0 < displacement.re * linear.re + displacement.im * linear.im

/-- Every full retained chord gives the same original dyadic residual target. -/
private theorem full_target_eq (path : ParameterPath overlaps requested)
    (chord : ParameterChord overlaps path.sampling.stage) (member : chord ∈ path.chords) :
    ((chord.parameter 0 - chord.parameter 1) ^ 2) ^ 2 / 2 =
      (quarterRadius 1 path.sampling.depth) ^ 2 / 2 := by
  have scalar : (chord.parameter 0 - chord.parameter 1) ^ 2 =
      (chord.1.endpoint.parameter - chord.2.endpoint.parameter) ^ 2 := by
    unfold ParameterChord.parameter
    ring1
  have gap : (chord.parameter 0 - chord.parameter 1) ^ 2 = quarterRadius 1 path.sampling.depth :=
    scalar.trans (path.displacement chord member)
  exact congrArg (fun width : Fraction.Rational => width ^ 2 / 2) gap

/-- Transport the residual selection and retain its original computed stage. -/
private def transportRequest {scale first last : Fraction.Rational} {current : Nat}
    (request : Search.Selection scale current first) (same : first = last) :
    {paid : Search.Selection scale current last // paid.stage = request.stage} := by
  cases same
  exact ⟨request, rfl⟩

/-- A retained supporting chord reads its original joined time without changing either endpoint bank. -/
private theorem chord_parameter {polygon : Polygon path} {index : Fin polygon.joinedReadings.length}
    (actual : ParameterChord overlaps path.sampling.stage) (same : actual = BoundaryCurve.chord polygon index)
    (time : Fraction.Rational) : actual.parameter time = parameter polygon index time := by
  rewrite [same]
  unfold ParameterChord.parameter
  exact (parameter_read polygon index time).symm

/-- Exact time identities transport supplied original packet banks through the original forward law.

Only the scalar time indices change. Both packet banks are the supplied
values, including their original progressive input programs and signed
occurrence owners; no point or packet bank is produced by the transport.
-/
private theorem forward_of_readings {sampling : ParameterSampling overlaps requested}
    (prepared : sampling.DirectionPreparation) (path : ParameterPath overlaps requested)
    (pathEq : path = prepared.path)
    (chord : ParameterChord overlaps path.sampling.stage) (member : chord ∈ path.chords)
    (index : Fin cycle.edges.length) {firstTime lastTime : Fraction.Rational}
    (firstInside : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastInside : 0 ≤ lastTime ∧ lastTime ≤ 1)
    (firstEq : firstTime = chord.parameter 0) (lastEq : lastTime = chord.parameter 1)
    (firstReadings : overlaps.At firstTime firstInside) (lastReadings : overlaps.At lastTime lastInside)
    (request : Search.Selection 1 path.sampling.stage (((chord.parameter 0 - chord.parameter 1) ^ 2) ^ 2 / 2))
    {firstStage lastStage : Nat} (firstLater : request.stage ≤ firstStage) (lastLater : request.stage ≤ lastStage) :
    let actual := (firstReadings.overlap index).input.sample firstStage -
      (lastReadings.overlap index).input.sample lastStage
    let linear := (Dense.Gaussian.GCD.derivative curve.polynomial).eval
      ((boundary.occurrence (cycle.source index).position).point lastTime) *
      ((boundary.occurrence (cycle.source index).position).point firstTime -
        (boundary.occurrence (cycle.source index).position).point lastTime) /
          (Dense.Gaussian.GCD.derivative path.sampling.powerPolynomial).eval
            ((lastReadings.overlap index).input.sample lastStage)
    0 < actual.re * linear.re + actual.im * linear.im := by
  cases firstEq
  cases lastEq
  exact prepared.curve_forward path pathEq chord member index
    (by constructor <;> decide) (by constructor <;> decide) (by decide)
    firstReadings lastReadings request firstLater lastLater

/-- Any selection at the common full-chord target pays every saved endpoint pair. -/
private theorem forward {sampling : ParameterSampling overlaps requested}
    (prepared : sampling.DirectionPreparation) (path : ParameterPath overlaps requested)
    (pathEq : path = prepared.path) (polygon : Polygon path) (bank : EndpointBank polygon)
    (request : Search.Selection 1 path.sampling.stage ((quarterRadius 1 path.sampling.depth) ^ 2 / 2)) :
    Forward polygon bank request := by
  intro index firstStage lastStage firstLater lastLater
  let source := bank.source index
  let target := bank.target index
  let actual := source.chord
  have same : actual = BoundaryCurve.chord polygon index := source.chord_eq
  have member : actual ∈ path.chords :=
    Eq.mpr (congrArg (fun chord : ParameterChord overlaps path.sampling.stage => chord ∈ path.chords) same)
      (chord_mem polygon index)
  let firstTime := parameter polygon index 0
  let lastTime := parameter polygon index 1
  have firstEq : firstTime = actual.parameter 0 :=
    (chord_parameter (polygon := polygon) (index := index) actual same 0).symm
  have lastEq : lastTime = actual.parameter 1 :=
    (chord_parameter (polygon := polygon) (index := index) actual same 1).symm
  have firstInside : 0 ≤ firstTime ∧ firstTime ≤ 1 :=
    parameter_inside polygon index (time := 0) (by constructor <;> decide)
  have lastInside : 0 ≤ lastTime ∧ lastTime ≤ 1 :=
    parameter_inside polygon index (time := 1) (by constructor <;> decide)
  have targetEq := full_target_eq path actual member
  let paid := transportRequest request targetEq.symm
  have firstPaid : paid.val.stage ≤ firstStage := paid.property.trans_le firstLater
  have lastPaid : paid.val.stage ≤ lastStage := paid.property.trans_le lastLater
  have positive := forward_of_readings prepared path pathEq actual member (row polygon index)
    firstInside lastInside firstEq lastEq source.readings target.readings paid.val firstPaid lastPaid
  exact positive

/-- Compute one original full-chord request certifying every actual saved endpoint pair.

The first saved source contributes its actual retained chord to the
original finite residual search. Its exact dyadic displacement transports
that same complete selection to the common target. The original direction
preparation proves all later endpoint comparisons using this one receipt;
it is used only in the proof, and no curve program or packet bank is built.
-/
def directionRequest (path : ParameterPath overlaps requested) (polygon : Polygon path) (bank : EndpointBank polygon)
    {sampling : ParameterSampling overlaps requested} (prepared : sampling.DirectionPreparation)
    (pathEq : path = prepared.path) :
    {request : Search.Selection 1 path.sampling.stage ((quarterRadius 1 path.sampling.depth) ^ 2 / 2) //
      Forward polygon bank request} := by
  let first : Fin polygon.joinedReadings.length := ⟨0, polygon.joinedReadings_pos⟩
  let actual := (bank.source first).chord
  have same : actual = BoundaryCurve.chord polygon first := (bank.source first).chord_eq
  have member : actual ∈ path.chords := by
    rewrite [same]
    exact chord_mem polygon first
  let original := path.curveDirectionRequest actual member 0 1 (by decide)
  let request := (transportRequest original (full_target_eq path actual member)).val
  exact ⟨request, forward prepared path pathEq polygon bank request⟩

end ParameterPath.Polygon.BoundaryCurve.EndpointBank

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
