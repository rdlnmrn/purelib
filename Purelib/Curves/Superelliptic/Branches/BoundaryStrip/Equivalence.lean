module

public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip
import Purelib.Curves.Superelliptic.Branches.BoundaryCurve
import Purelib.Curves.Superelliptic.Branches.BoundaryCurve.Comparison
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Geometry
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Separation
import Purelib.Curves.Superelliptic.Charts.Branch.Progressive
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Affine
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Curves.Superelliptic.Branches.Grid.Frame.Overlap
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Affine.Segment

/-!
# Operational equivalences of original retained strip streams

Two endpoint readings of one cyclic seam retain their original named
comparison. Two preparations at the same original edge time retain a
common geometric residual. In each case the actual supplied strip stream
values keep their own input programs, cache identities and independent
observation meanings at the same unit fibre coefficient.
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
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (Equivalent NamedEquivalent)
open Purelib.Approximation.Rational
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_antitone quarterRadius_eq_mul_pow)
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
  {square : Purelib.Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}

namespace ParameterPath.Polygon.BoundaryCurve

namespace Preparation

/-- Unit affine fibres transport an actual original input comparison at the same independent stages.

The origin, both original inputs and both supplied output streams are
actual values. Scalar sample readbacks transfer the original comparison
without changing its requested starts, target or selected sample indices.
-/
private def affine_streams_equivalent (origin : Canonical) (fibre : Fraction.Rational)
    (fibreUnit : 0 ≤ fibre ∧ fibre ≤ 1)
    (incomingInput outgoingInput incomingStream outgoingStream : GeometricApproximation)
    (inputEquivalent : Equivalent incomingInput.toApproximation outgoingInput.toApproximation)
    (incomingSamples : ∀ stage, incomingStream.sample stage =
      Affine.line origin (incomingInput.sample stage - origin) fibre)
    (outgoingSamples : ∀ stage, outgoingStream.sample stage =
      Affine.line origin (outgoingInput.sample stage - origin) fibre) :
    Equivalent incomingStream.toApproximation outgoingStream.toApproximation where
  compare := by
    intro incomingStart outgoingStart target positive
    let comparison := inputEquivalent.compare incomingStart outgoingStart target positive
    exact
      { leftIndex := comparison.leftIndex
        rightIndex := comparison.rightIndex
        left_ge := comparison.left_ge
        right_ge := comparison.right_ge
        close := by
          intro incomingStage outgoingStage incomingLater outgoingLater
          have incomingRead := (GeometricApproximation.toApproximation_sample incomingStream incomingStage).trans
            (incomingSamples incomingStage)
          have outgoingRead := (GeometricApproximation.toApproximation_sample outgoingStream outgoingStage).trans
            (outgoingSamples outgoingStage)
          have streamReading := congrArg₂
            (fun first last : Canonical => Gaussian.Norm.Basic.normSq (first - last)) incomingRead outgoingRead
          have contraction := Affine.Segment.normSq_line_sub_line_same_source_le origin
            (incomingInput.sample incomingStage) (outgoingInput.sample outgoingStage) fibreUnit
          have inputReading := congrArg₂
            (fun first last : Canonical => Gaussian.Norm.Basic.normSq (first - last))
            (GeometricApproximation.toApproximation_sample incomingInput incomingStage)
            (GeometricApproximation.toApproximation_sample outgoingInput outgoingStage)
          have close := inputReading.symm.trans_lt (comparison.close incomingLater outgoingLater)
          exact (streamReading.trans_le contraction).trans_lt close }

/-- Two affine stream comparisons meet at the same supplied scalar origin.

The independent original origins, inputs and saved output streams remain
actual values. Their scalar origin identities transport only the sample
laws before the original affine comparison keeps its starts and indices.
-/
private def affine_streams_equivalent_of_origins
    (incomingOrigin outgoingOrigin join : Canonical)
    (incomingOrigin_eq : incomingOrigin = join) (outgoingOrigin_eq : outgoingOrigin = join)
    (fibre : Fraction.Rational) (fibreUnit : 0 ≤ fibre ∧ fibre ≤ 1)
    (incomingInput outgoingInput incomingStream outgoingStream : GeometricApproximation)
    (inputEquivalent : Equivalent incomingInput.toApproximation outgoingInput.toApproximation)
    (incomingSamples : ∀ stage, incomingStream.sample stage =
      Affine.line incomingOrigin (incomingInput.sample stage - incomingOrigin) fibre)
    (outgoingSamples : ∀ stage, outgoingStream.sample stage =
      Affine.line outgoingOrigin (outgoingInput.sample stage - outgoingOrigin) fibre) :
    NamedEquivalent incomingStream.toApproximation.toNamed outgoingStream.toApproximation.toNamed := by
  have incomingRead (stage : Nat) : incomingStream.sample stage =
      Affine.line join (incomingInput.sample stage - join) fibre :=
    (incomingSamples stage).trans
      (congrArg (fun origin : Canonical => Affine.line origin (incomingInput.sample stage - origin) fibre)
        incomingOrigin_eq)
  have outgoingRead (stage : Nat) : outgoingStream.sample stage =
      Affine.line join (outgoingInput.sample stage - join) fibre :=
    (outgoingSamples stage).trans
      (congrArg (fun origin : Canonical => Affine.line origin (outgoingInput.sample stage - origin) fibre)
        outgoingOrigin_eq)
  exact Equivalent.toNamed (affine_streams_equivalent join fibre fibreUnit
    incomingInput outgoingInput incomingStream outgoingStream inputEquivalent incomingRead outgoingRead)

/-- The saved original separation admits its same retained polygon through the exact supplied-path identity.

Only the original embeddedness proof is transported. The saved sampling,
directions and retained path stay actual values, and the separation's
original caches are not constructed again.
-/
private theorem embedded_of_saved_separation
    (seed : Separation.SamplingPreparation overlaps requested)
    (directions : seed.sampling.DirectionPreparation)
    (retained : {path : ParameterPath overlaps seed.budget // path = directions.refineSeams.path})
    (saved : Separation overlaps requested)
    (saved_eq : saved = Separation.ofDirections overlaps seed directions retained)
    (polygon : Polygon retained.val) : polygon.Embedded := by
  let property (separated : Separation overlaps requested) : Prop :=
    ∀ candidate : Polygon separated.path, candidate.Embedded
  have original : property saved := fun candidate => saved.embedded candidate
  have same : property saved = property (Separation.ofDirections overlaps seed directions retained) :=
    congrArg property saved_eq
  have transported := Eq.mp same original
  exact transported polygon

/-- The same saved separated preparation admits its original retained polygon.

The generic saved-separation transport is applied once at the original
cached sampling seed, directions and retained path. No preparation value
or executable geometry is reconstructed.
-/
private theorem polygon_embedded_of_prepared
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) :
    G.polygon.Embedded := by
  exact embedded_of_saved_separation (overlaps := overlaps) (requested := requested)
    G.samplingPreparation G.localPreparation.balanced.2.2.val G.localPreparation.retained
    G.separation G.separation_eq G.polygon

/-- A saved geometric stream keeps the supplied original affine sample law.

Only the scalar sample is transported. The original and saved streams,
origin, input and fibre parameter remain actual values outside this proof.
-/
private theorem affine_samples_of_saved (original saved : GeometricApproximation)
    (origin : Canonical) (input : GeometricApproximation) (fibre : Fraction.Rational)
    (same : saved = original)
    (samples : ∀ stage, original.sample stage =
      Affine.line origin (input.sample stage - origin) fibre) (stage : Nat) :
    saved.sample stage = Affine.line origin (input.sample stage - origin) fibre :=
  (congrArg (fun value : GeometricApproximation => value.sample stage) same).trans (samples stage)

/-- The complete seam comparison over one original polygon and its supplied strip-producing function.

The function value indexes the two saved-stream identities. The original
endpoint bank, count, neighboring occurrences and independent streams
remain the original arguments of this exact function type.
-/
private def RetainedSeamInputsEquivalent {path : ParameterPath overlaps requested}
    (polygon : Polygon path)
    (produce : {index : Fin polygon.joinedReadings.length} → {time : Fraction.Rational} →
      {unit : 0 ≤ time ∧ time ≤ 1} → Preparation polygon index time unit →
      Fraction.Rational → GeometricApproximation) : Type 3 :=
  ∀ (bank : EndpointBank polygon)
    (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (_bank_eq : bank = EndpointBank.ofPolygon polygon count count_eq)
    (index next : Fin polygon.joinedReadings.length)
    (_next_eq : next = Successor.cyclicSuccessor polygon.joinedReadings_pos index)
    (fibre : Fraction.Rational) (_fibreUnit : 0 ≤ fibre ∧ fibre ≤ 1)
    (incomingStream outgoingStream : GeometricApproximation)
    (_incoming_eq : incomingStream = produce (bank.target index) fibre)
    (_outgoing_eq : outgoingStream = produce (bank.source next) fibre),
    NamedEquivalent incomingStream.toApproximation.toNamed outgoingStream.toApproximation.toNamed

/-- The original endpoint comparison transports through the supplied strip producer to both saved streams.

The polygon, corner bank, collar and producer are actual original values.
Its universal scalar law supplies the two affine readbacks, while one
original cyclicJoin and inputs_equivalent retain the endpoint comparison.
No producer query is needed to replace either supplied saved stream.
-/
private def seam_equivalent_of_producer {path : ParameterPath overlaps requested}
    (polygon : Polygon path) (directions : polygon.CornerDirections) (collar : Collar polygon directions)
    (produce : {index : Fin polygon.joinedReadings.length} → {time : Fraction.Rational} →
      {unit : 0 ≤ time ∧ time ≤ 1} → Preparation polygon index time unit →
      Fraction.Rational → GeometricApproximation)
    (samples : ∀ {index : Fin polygon.joinedReadings.length} {time : Fraction.Rational}
      {unit : 0 ≤ time ∧ time ≤ 1} (prepared : Preparation polygon index time unit)
      (fibre : Fraction.Rational) (stage : Nat),
      (produce prepared fibre).sample stage =
        Affine.line (Collar.innerPoint polygon collar index time)
          ((prepared.readings.overlap (row polygon index)).input.sample stage -
            Collar.innerPoint polygon collar index time) fibre)
    (embedded : polygon.Embedded) : RetainedSeamInputsEquivalent polygon produce := by
  intro bank count count_eq bank_eq index next next_eq fibre fibreUnit incomingStream outgoingStream
    incoming_eq outgoing_eq
  let incoming := bank.target index
  let outgoing := bank.source next
  let incomingInput := (incoming.readings.overlap (row polygon index)).input
  let outgoingInput := (outgoing.readings.overlap (row polygon next)).input
  let join := collar.inner next
  let joined := EndpointBank.cyclicJoin polygon bank count count_eq bank_eq embedded index
  let channels := joined.2.transport rfl
    (congrArg (fun position => (bank.source position).coordinate.image.2.name) next_eq).symm
  let inputEquivalent := inputs_equivalent incoming outgoing channels
  have incomingInner : Collar.innerPoint polygon collar index 1 = join :=
    ((Collar.inner_point_eq polygon collar index 1).trans (Affine.line_one _ _)).trans
      (congrArg collar.inner next_eq.symm)
  have outgoingInner : Collar.innerPoint polygon collar next 0 = join :=
    (Collar.inner_point_eq polygon collar next 0).trans (Affine.line_zero _ _)
  have incomingSamples := affine_samples_of_saved (produce incoming fibre) incomingStream
    (Collar.innerPoint polygon collar index 1) incomingInput fibre incoming_eq (samples incoming fibre)
  have outgoingSamples := affine_samples_of_saved (produce outgoing fibre) outgoingStream
    (Collar.innerPoint polygon collar next 0) outgoingInput fibre outgoing_eq (samples outgoing fibre)
  exact affine_streams_equivalent_of_origins
    (Collar.innerPoint polygon collar index 1) (Collar.innerPoint polygon collar next 0) join
    incomingInner outgoingInner fibre fibreUnit incomingInput outgoingInput incomingStream outgoingStream
    inputEquivalent incomingSamples outgoingSamples

/-- The complete original seam comparison over the same supplied bank and saved strip streams.

This exact function view retains the original argument order, modes,
endpoint construction identities and resulting comparison. Its public
body contains no new data owner or required caller certificate.
-/
@[expose] public def SeamInputsEquivalent
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) : Type 3 :=
  ∀ (bank : EndpointBank G.polygon)
    (count : Nat) (count_eq : count = G.polygon.joinedReadings.length)
    (_bank_eq : bank = EndpointBank.ofPolygon G.polygon count count_eq)
    (index next : Fin G.polygon.joinedReadings.length)
    (_next_eq : next = Successor.cyclicSuccessor G.polygon.joinedReadings_pos index)
    (fibre : Fraction.Rational) (_fibreUnit : 0 ≤ fibre ∧ fibre ≤ 1)
    (incomingStream outgoingStream : GeometricApproximation)
    (_incoming_eq : incomingStream = stripInput G (bank.target index) fibre)
    (_outgoing_eq : outgoingStream = stripInput G (bank.source next) fibre),
    NamedEquivalent incomingStream.toApproximation.toNamed outgoingStream.toApproximation.toNamed

/-- The two saved endpoint strip streams have the original cyclic seam comparison.

The original strip operation is supplied as one function value after G.
The generic seam function owns the remaining dependent argument telescope;
its original endpoint comparison and unit affine contraction preserve
both saved streams and every requested start, target and selected index.
-/
public def stripInput_seam_equivalent
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) : SeamInputsEquivalent G :=
  seam_equivalent_of_producer (overlaps := overlaps) (requested := G.samplingPreparation.budget)
    G.polygon G.directions G.collar
    (stripInput (overlaps := overlaps) (requested := requested) G)
    (stripInput_sample (overlaps := overlaps) (requested := requested) G)
    (polygon_embedded_of_prepared (overlaps := overlaps) (requested := requested) G)

/-- Two actual preparations at the same original edge time give equivalent saved unit-fibre streams.

The signed occurrence's original movement bound compares both retained
source programs at their separate overlap clamps. Equal time cancels the
spatial term. Unit affine contraction gives a geometric residual for the
two supplied strip streams, and the original residual comparison retains
all independent later observations. Neither a comparison nor sample
equality is supplied by the caller.
-/
public def stripInput_same_time_equivalent
    (G : Collar.SeparatedBalancedPreparation cycle overlaps requested)
    {index : Fin G.polygon.joinedReadings.length}
    {time : Fraction.Rational}
    {firstUnit : 0 ≤ time ∧ time ≤ 1} {lastUnit : 0 ≤ time ∧ time ≤ 1}
    (first : Preparation G.polygon index time firstUnit)
    (last : Preparation G.polygon index time lastUnit)
    (fibre : Fraction.Rational) (fibreUnit : 0 ≤ fibre ∧ fibre ≤ 1)
    (firstStream lastStream : GeometricApproximation)
    (first_eq : firstStream = stripInput G first fibre)
    (last_eq : lastStream = stripInput G last fibre) :
    NamedEquivalent firstStream.toApproximation.toNamed lastStream.toApproximation.toNamed := by
  let polygon := G.polygon
  let collar := G.collar
  let inner := Collar.innerPoint polygon collar index time
  let entry := row polygon index
  let occurrence := boundary.occurrence (cycle.source entry).position
  let firstOverlap := first.readings.overlap entry
  let lastOverlap := last.readings.overlap entry
  let scale := (32 : Fraction.Rational) / occurrence.derivativeMargin
  have marginPositive : 0 < occurrence.derivativeMargin := occurrence.derivativeMargin_positive
  have scaleNonnegative : 0 ≤ scale := (Field.div_pos_direct
    (Fraction.Cast.Order.natCast_pos_direct (n := 32) (by decide)) marginPositive).le
  let compared := GeometricApproximation.equivalent_of_residual firstStream lastStream scale scaleNonnegative (by
    intro stage
    have inputBound := same_time_inputs_bound first last firstOverlap.input lastOverlap.input rfl rfl stage
    have firstRead := (congrArg (fun stream : GeometricApproximation => stream.sample stage) first_eq).trans
      (stripInput_sample G first fibre stage)
    have lastRead := (congrArg (fun stream : GeometricApproximation => stream.sample stage) last_eq).trans
      (stripInput_sample G last fibre stage)
    have stripSamples := congrArg₂ (fun source target : Canonical =>
      Gaussian.Norm.Basic.normSq (source - target)) firstRead lastRead
    have contraction := Affine.Segment.normSq_line_sub_line_same_source_le inner
      (firstOverlap.input.sample stage) (lastOverlap.input.sample stage) fibreUnit
    exact stripSamples.trans_le (contraction.trans inputBound))
  exact Equivalent.toNamed compared

end Preparation

end ParameterPath.Polygon.BoundaryCurve

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
