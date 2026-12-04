module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
public import Purelib.Geometry.Rational.Plane.Turn.Path.Branch.Chart
public import Purelib.Integration.Program.Gaussian.Approximation
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Parameter
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Units
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Tactic.QuotientFreeOmega

/-! # Paid endpoint products on original charted intervals -/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Chart

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

variable {parameter : Rational}

/-- The winding contribution of one actual chart product at its original anchor. -/
@[expose] def productCount (phase source : Lifted parameter) : Int :=
  phase.winding + Direction.carry phase.positive phase.direction source.direction

/-- The original phase head with its actual retained integer winding in the same period units. -/
@[expose] def phaseHead (head period : CoherentNamed) (phase : Lifted parameter) : CoherentNamed :=
  CoherentNamed.add head (CoherentNamed.mul (CoherentNamed.Coherence.exact (phase.winding : Canonical)) period)

/-- Read one paid chart product at the same source and image anchors.

The canonical product comparison concerns the projected phase. The
original phase lift supplies its own signed whole-period increment,
and the actual product direction identifies the appropriate carry.
-/
def product_reading (phase source image : Lifted parameter)
    (product : image = Lifted.compose phase source) (head first last period : CoherentNamed)
    (projected : Reading head first last period (Direction.branchCarry source.direction image.direction))
    (lifted : CoherentNamed) (liftedOriginal : lifted = phaseHead head period phase) :
    Reading lifted first last period (productCount phase source) := by
  have direction := (congrArg Lifted.direction product).trans (Lifted.compose_direction phase source)
  have swapped := direction.trans (Direction.multiply_comm phase.positive phase.direction source.direction)
  have carry := (Direction.carry_of_product phase.positive source.direction phase.direction image.direction
    swapped).symm.trans (Direction.carry_comm phase.positive source.direction phase.direction)
  have count : Direction.branchCarry source.direction image.direction + phase.winding =
      productCount phase source := by
    rewrite [carry, productCount]
    exact Int.add_comm _ _
  let retained := Reading.addPeriod head first last period
    (Direction.branchCarry source.direction image.direction) phase.winding projected
  cases liftedOriginal
  exact Eq.ndrec (motive := fun count : Int => Reading (phaseHead head period phase) first last period count)
    retained count

/-- Reverse the same paid endpoint product, swapping anchors and negating its count. -/
private def reverse_reading (head first last period : CoherentNamed) (count : Int)
    (reading : Reading head first last period count) :
    Reading (CoherentNamed.neg head) last first period (-count) := by
  have signed : ((-count : Int) : Canonical) = -(count : Canonical) := Purelib.Algebra.Ring.IntCast.neg count
  unfold Reading at reading ⊢
  rewrite [signed]
  exact (coherentNeg_respects _ _ reading).trans (reverseAnchored first last period (count : Canonical))

set_option genInjectivity false in
/-- A mapped interval keeps its three original branches and both completed product readings.

The source and image scans use their original phase branch and signed
product law. Both endpoint products keep distinct canonical observations
in the same period. The mapped motion and the native source retain their
actual programmes, while the corrected head retains its original sum.
-/
structure Passage (reference : Source parameter)
    (period : CoherentNamed × Geometric.GeometricApproximation) (first last : CoherentNamed)
    {nativeProgram : RefinementProgram} (native : nativeProgram.Observation) where
  /-- The retained phase edge. -/
  phaseEdge : PolynomialEdge
  /-- The original source field edge. -/
  sourceEdge : PolynomialEdge
  /-- The independently scanned mapped field edge. -/
  imageEdge : PolynomialEdge
  /-- The original phase scan. -/
  phase : Path.Winding.Comparison phaseEdge parameter
  /-- The original source scan. -/
  source : Path.Winding.Comparison sourceEdge parameter
  /-- The original mapped field scan. -/
  image : Path.Winding.Comparison imageEdge parameter
  /-- The saved incoming phase lift. -/
  phaseInitial : Lifted parameter
  /-- The saved incoming native field lift. -/
  sourceInitial : Lifted parameter
  /-- The actual phase branch and its stored terminal. -/
  phaseBranch : Path.Branch phase.traversal phaseInitial
  /-- The actual source branch and its stored terminal. -/
  sourceBranch : Path.Branch source.traversal sourceInitial
  /-- The actual mapped branch with its original terminal product. -/
  product : {branch : Path.Branch image.traversal (Lifted.compose phaseInitial sourceInitial) //
    branch.final = Lifted.compose phaseBranch.final sourceBranch.final}
  /-- The original phase observation at entry. -/
  phaseFirst : Observation reference period phaseInitial.direction
  /-- The original phase observation at exit. -/
  phaseLast : Observation reference period phaseBranch.final.direction
  /-- The original native observation at entry. -/
  sourceFirst : Observation reference period sourceInitial.direction
  /-- The original native observation at exit. -/
  sourceLast : Observation reference period sourceBranch.final.direction
  /-- The original mapped observation at entry. -/
  imageFirst : Observation reference period (Lifted.compose phaseInitial sourceInitial).direction
  /-- The original mapped observation at exit. -/
  imageLast : Observation reference period product.val.final.direction
  /-- The chosen chronological first anchor is the same native observation. -/
  sourceFirstOriginal : sourceFirst.fold.1 = first
  /-- The chosen chronological last anchor is the same native observation. -/
  sourceLastOriginal : sourceLast.fold.1 = last
  /-- The genuine entry product reading before adding the phase's retained winding. -/
  entry : Reading phaseFirst.fold.1 sourceFirst.fold.1 imageFirst.fold.1 period.1
    (Direction.branchCarry sourceInitial.direction (Lifted.compose phaseInitial sourceInitial).direction)
  /-- The genuine terminal product reading before adding the phase's retained winding. -/
  exit : Reading phaseLast.fold.1 sourceLast.fold.1 imageLast.fold.1 period.1
    (Direction.branchCarry sourceBranch.final.direction product.val.final.direction)
  /-- The original moving mapped programme. -/
  motionProgram : RefinementProgram
  /-- The actual moving mapped observation. -/
  motion : motionProgram.Observation
  /-- The moving programme has the independent mapped scan's actual signed count. -/
  motionReading : Reading motion.output imageFirst.fold.1 imageLast.fold.1 period.1 image.traversal.crossings
  /-- The native observation has the independent source scan's actual signed count. -/
  nativeReading : Reading native.output first last period.1 source.traversal.crossings
  /-- The saved entry phase head in whole-period units. -/
  entryHead : CoherentNamed
  /-- The saved exit phase head in whole-period units. -/
  exitHead : CoherentNamed
  /-- Entry reads exactly its original lifted phase. -/
  entryHeadOriginal : entryHead = phaseHead phaseFirst.fold.1 period.1 phaseInitial
  /-- Exit reads exactly its original lifted phase. -/
  exitHeadOriginal : exitHead = phaseHead phaseLast.fold.1 period.1 phaseBranch.final
  /-- The actual corrected angular head. -/
  corrected : CoherentNamed
  /-- The corrected sum keeps the entry, moving field, and inverse exit in that order. -/
  correctedOriginal : corrected =
    CoherentNamed.add entryHead (CoherentNamed.add motion.output (CoherentNamed.neg exitHead))

namespace Passage

variable {reference : Source parameter} {period : CoherentNamed × Geometric.GeometricApproximation}
  {first last : CoherentNamed} {nativeProgram : RefinementProgram} {native : nativeProgram.Observation}

/-- The existing phase and source lifts pay the actual entry product at the original anchors. -/
def entry_reading (row : Passage reference period first last native) :
    Reading row.entryHead first row.imageFirst.fold.1 period.1
      (productCount row.phaseInitial row.sourceInitial) := by
  have paid := product_reading row.phaseInitial row.sourceInitial _ rfl row.phaseFirst.fold.1
    row.sourceFirst.fold.1 row.imageFirst.fold.1 period.1 row.entry row.entryHead row.entryHeadOriginal
  rewrite [row.sourceFirstOriginal] at paid
  exact paid

/-- The two actual stored terminal lifts pay the exit's forward product at the original anchors. -/
def exit_reading (row : Passage reference period first last native) :
    Reading row.exitHead last row.imageLast.fold.1 period.1
      (productCount row.phaseBranch.final row.sourceBranch.final) := by
  have paid := product_reading row.phaseBranch.final row.sourceBranch.final _ row.product.property
    row.phaseLast.fold.1 row.sourceLast.fold.1 row.imageLast.fold.1 period.1 row.exit row.exitHead row.exitHeadOriginal
  rewrite [row.sourceLastOriginal] at paid
  exact paid

/-- A retained phase head reads its projected observation from the exact zero anchor. -/
private def phase_reading (head period : CoherentNamed) (phase : Lifted parameter) :
    Reading (phaseHead head period phase) (CoherentNamed.Coherence.exact 0) head period phase.winding := by
  let zero := CoherentNamed.Coherence.exact 0
  let turns := CoherentNamed.mul (CoherentNamed.Coherence.exact (phase.winding : Canonical)) period
  have negative : NamedEquivalent (CoherentNamed.neg zero).name zero.name :=
    (Arithmetic.Neg.exactNeg (0 : Canonical)).transport rfl
      (congrArg (fun value : Canonical => (CoherentNamed.Coherence.exact value).name)
        (by decide : -0 = (0 : Canonical)))
  have projected : NamedEquivalent head.name (subtractName head zero).name := by
    unfold subtractName
    exact (Arithmetic.Add.coherentAdd_zero_right head).symm.trans
      (coherentAdd_respects head head zero (CoherentNamed.neg zero)
        (NamedEquivalent.refl head.name) negative.symm)
  exact coherentAdd_respects head (subtractName head zero) turns turns
    projected (NamedEquivalent.refl turns.name)

/-- The difference of the two unwrapped phase heads reads the actual phase-branch displacement.

Each stored phase anchor retains the phase lift's own winding. The two
observations and that signed difference refer to the phase scan itself.
-/
def phase_displacement (row : Passage reference period first last native) :
    Reading (subtractName row.exitHead row.entryHead) row.phaseFirst.fold.1 row.phaseLast.fold.1 period.1
      (row.phaseBranch.final.winding - row.phaseInitial.winding) := by
  let zero := CoherentNamed.Coherence.exact 0
  let first := row.phaseFirst.fold.1
  let last := row.phaseLast.fold.1
  have entry : Reading row.entryHead zero first period.1 row.phaseInitial.winding := by
    rewrite [row.entryHeadOriginal]
    exact phase_reading first period.1 row.phaseInitial
  have exit : Reading row.exitHead zero last period.1 row.phaseBranch.final.winding := by
    rewrite [row.exitHeadOriginal]
    exact phase_reading last period.1 row.phaseBranch.final
  let reversed := reverse_reading row.entryHead zero first period.1 row.phaseInitial.winding entry
  have order : NamedEquivalent (subtractName row.exitHead row.entryHead).name
      (CoherentNamed.add (CoherentNamed.neg row.entryHead) row.exitHead).name := by
    unfold subtractName
    exact Arithmetic.Add.coherentAdd_comm row.exitHead (CoherentNamed.neg row.entryHead)
  let paid := Reading.joined first zero last period.1 (CoherentNamed.neg row.entryHead) row.exitHead
    (subtractName row.exitHead row.entryHead) (-row.phaseInitial.winding) row.phaseBranch.final.winding
    order reversed exit
  have signed : -row.phaseInitial.winding + row.phaseBranch.final.winding =
      row.phaseBranch.final.winding - row.phaseInitial.winding := by omega0
  exact Eq.ndrec (motive := fun count => Reading (subtractName row.exitHead row.entryHead)
    first last period.1 count) paid signed

/-- Removing the outgoing phase and applying the incoming phase restores the original native lift. -/
private theorem joined_initial (oldPhase newPhase oldSource newSource oldImage transition : Lifted parameter)
    (meeting : oldSource = newSource) (product : oldImage = Lifted.compose oldPhase oldSource)
    (transitionOriginal : transition = Lifted.compose oldPhase.inverse newPhase) :
    Lifted.compose transition oldImage = Lifted.compose newPhase newSource := by
  rewrite [transitionOriginal, product, Lifted.compose_interchange, Lifted.inverse_compose,
    Lifted.zero_compose, meeting]
  rfl

/-- The difference of the original product carries reads the actual image winding increment. -/
private theorem joined_count {target : Rational}
    (oldPhase oldSource oldImage : Lifted parameter) (newPhase newSource : Lifted target)
    (meeting : oldSource.winding = newSource.winding)
    (product : oldImage = Lifted.compose oldPhase oldSource) :
    -productCount oldPhase oldSource + productCount newPhase newSource =
      (Lifted.compose newPhase newSource).winding - oldImage.winding := by
  have exitRead := congrArg Lifted.winding product
  rewrite [Lifted.compose_winding] at exitRead
  have entryRead := Lifted.compose_winding newPhase newSource
  dsimp only [productCount]
  omega0

/-- A chart join keeps the actual next scan, continued lift, and its paid signed contribution. -/
abbrev Join {start finish : CoherentNamed} {nextProgram : RefinementProgram}
    {next : nextProgram.Observation} (left : Passage reference period first last native)
    (right : Passage reference period start finish next) (transition : Lifted parameter) :=
  {continued : Path.Branch right.image.traversal (Lifted.compose transition left.product.val.final) //
    HEq continued right.product.val} ×
  (count : {value : Int //
      value = -(productCount left.phaseBranch.final left.sourceBranch.final) +
        productCount right.phaseInitial right.sourceInitial ∧
      value = (Lifted.compose right.phaseInitial right.sourceInitial).winding - left.product.val.final.winding}) ×
  Reading (CoherentNamed.add (CoherentNamed.neg left.exitHead) right.entryHead)
    left.imageLast.fold.1 right.imageFirst.fold.1 period.1 count.val

/-- Consecutive chart products at the same native lift pay the admitted direct chart join.

The transition is the original full lifted chart action at the join. Its
cocycle identifies the next scan's exact initial lift. Reversing the
outgoing endpoint product and adopting the next incoming product pays
their signed contribution through the common native anchor.
-/
def joined_products {start finish : CoherentNamed} {nextProgram : RefinementProgram}
    {next : nextProgram.Observation} (left : Passage reference period first last native)
    (right : Passage reference period start finish next) (meeting : last = start)
    (nativeMeeting : left.sourceBranch.final = right.sourceInitial)
    (transition : Lifted parameter)
    (transitionOriginal : transition = Lifted.compose left.phaseBranch.final.inverse right.phaseInitial) :
    Join left right transition := by
  have continuedInitial := joined_initial left.phaseBranch.final right.phaseInitial
    left.sourceBranch.final right.sourceInitial left.product.val.final transition
    nativeMeeting left.product.property transitionOriginal
  let continued := Eq.ndrec (motive := Path.Branch right.image.traversal)
    right.product.val continuedInitial.symm
  have original : HEq continued right.product.val :=
    eqRec_heq (φ := Path.Branch right.image.traversal) continuedInitial.symm right.product.val
  let outgoing := productCount left.phaseBranch.final left.sourceBranch.final
  let incoming := productCount right.phaseInitial right.sourceInitial
  have signedCount := joined_count left.phaseBranch.final left.sourceBranch.final left.product.val.final
    right.phaseInitial right.sourceInitial (congrArg Lifted.winding nativeMeeting) left.product.property
  let reading := Reading.joined left.imageLast.fold.1 last right.imageFirst.fold.1 period.1
    (CoherentNamed.neg left.exitHead) right.entryHead _ _ _ (NamedEquivalent.refl _)
    (reverse_reading left.exitHead last left.imageLast.fold.1 period.1 _ left.exit_reading)
    (Eq.ndrec (motive := fun anchor => Reading right.entryHead anchor right.imageFirst.fold.1 period.1 incoming)
      right.entry_reading meeting.symm)
  exact ⟨⟨continued, original⟩, ⟨⟨-outgoing + incoming, rfl, signedCount⟩, reading⟩⟩

/-- Pay a chart join between independently observed period units.

The positive diagonal isometry transports the complete outgoing lifts.
Both calibrated endpoint observations and the original period comparison
use its same positive scalar. The arriving branch is the original scan
at the transported chart product, with its original signed count.
-/
def joined_inParameter {target : Rational} {targetReference : Source target}
    {targetPeriod : CoherentNamed × Geometric.GeometricApproximation}
    {start finish : CoherentNamed} {nextProgram : RefinementProgram} {next : nextProgram.Observation}
    (left : Passage reference period first last native) (right : Passage targetReference targetPeriod start finish next)
    (change : Pair.ParameterMap Rational parameter target) (positive : 0 < change.factor)
    (nativeMeeting : Lifted.transport change positive targetReference.positive left.sourceBranch.final =
      right.sourceInitial)
    (transition : Lifted target)
    (transitionOriginal : transition = Lifted.compose
      (Lifted.transport change positive targetReference.positive left.phaseBranch.final).inverse right.phaseInitial)
    (imageAnchor : Observation targetReference targetPeriod
      (Lifted.transport change positive targetReference.positive left.product.val.final).direction)
    (coefficient : CoherentNamed)
    (_coefficientOriginal : coefficient = CoherentNamed.Coherence.exact (⟨change.factor, 0⟩ : Canonical))
    (nativeScale : NamedEquivalent start.name (CoherentNamed.mul coefficient last).name)
    (imageScale : NamedEquivalent imageAnchor.fold.1.name (CoherentNamed.mul coefficient left.imageLast.fold.1).name)
    (periodScale : NamedEquivalent targetPeriod.1.name (CoherentNamed.mul coefficient period.1).name) :
    let oldImage := Lifted.transport change positive targetReference.positive left.product.val.final
    {continued : Path.Branch right.image.traversal (Lifted.compose transition oldImage) //
      HEq continued right.product.val} ×
    (count : {value : Int //
      value = -(productCount left.phaseBranch.final left.sourceBranch.final) +
        productCount right.phaseInitial right.sourceInitial ∧
      value = (Lifted.compose right.phaseInitial right.sourceInitial).winding - left.product.val.final.winding}) ×
    Reading (CoherentNamed.add (CoherentNamed.neg (CoherentNamed.mul coefficient left.exitHead)) right.entryHead)
      imageAnchor.fold.1 right.imageFirst.fold.1 targetPeriod.1 count.val := by
  dsimp only
  let transport := Lifted.transport change positive targetReference.positive
  have outgoingProduct : transport left.product.val.final =
      Lifted.compose (transport left.phaseBranch.final) (transport left.sourceBranch.final) :=
    (congrArg transport left.product.property).trans
      (Lifted.transport_compose change positive targetReference.positive left.phaseBranch.final left.sourceBranch.final)
  have continuedInitial := joined_initial (transport left.phaseBranch.final) right.phaseInitial
    (transport left.sourceBranch.final) right.sourceInitial (transport left.product.val.final) transition
    nativeMeeting outgoingProduct transitionOriginal
  let continued := Eq.ndrec (motive := Path.Branch right.image.traversal)
    right.product.val continuedInitial.symm
  have original : HEq continued right.product.val :=
    eqRec_heq (φ := Path.Branch right.image.traversal) continuedInitial.symm right.product.val
  let outgoing := productCount left.phaseBranch.final left.sourceBranch.final
  let incoming := productCount right.phaseInitial right.sourceInitial
  have nativeWinding := congrArg Lifted.winding nativeMeeting
  change left.sourceBranch.final.winding = right.sourceInitial.winding at nativeWinding
  have signedCount := joined_count left.phaseBranch.final left.sourceBranch.final left.product.val.final
    right.phaseInitial right.sourceInitial nativeWinding left.product.property
  let scaledExit := CoherentNamed.mul coefficient left.exitHead
  let exit := Reading.scale left.exitHead last left.imageLast.fold.1 period.1
    scaledExit start imageAnchor.fold.1 targetPeriod.1 coefficient outgoing left.exit_reading
    (NamedEquivalent.refl scaledExit.name) nativeScale imageScale periodScale
  let reversed := reverse_reading scaledExit start imageAnchor.fold.1 targetPeriod.1 outgoing exit
  let paid := Reading.joined imageAnchor.fold.1 start right.imageFirst.fold.1 targetPeriod.1
    (CoherentNamed.neg scaledExit) right.entryHead _ (-outgoing) incoming (NamedEquivalent.refl _)
    reversed right.entry_reading
  exact ⟨⟨continued, original⟩, ⟨⟨-outgoing + incoming, rfl, signedCount⟩, paid⟩⟩

/-- Both endpoint products recover the native field's actual signed reading.

The original independently paid mapped motion has its own path integral.
The two endpoint products are inserted at its entry and inverse exit.
The full signed count follows from the original product branch.
-/
def reading (row : Passage reference period first last native) :
    Reading row.corrected first last period.1 row.source.traversal.crossings := by
  let tail := CoherentNamed.add row.motion.output (CoherentNamed.neg row.exitHead)
  let leave := productCount row.phaseBranch.final row.sourceBranch.final
  let enter := productCount row.phaseInitial row.sourceInitial
  let reversed := reverse_reading row.exitHead last row.imageLast.fold.1 period.1 leave row.exit_reading
  let moving := Reading.joined row.imageFirst.fold.1 row.imageLast.fold.1 last period.1
    row.motion.output (CoherentNamed.neg row.exitHead) tail row.image.traversal.crossings (-leave)
    (NamedEquivalent.refl _) row.motionReading reversed
  have original : row.corrected = CoherentNamed.add row.entryHead tail := row.correctedOriginal
  let corrected := Reading.joined first row.imageFirst.fold.1 last period.1 row.entryHead tail row.corrected
    enter (row.image.traversal.crossings + -leave)
    ((NamedEquivalent.refl _).transport (congrArg CoherentNamed.name original.symm) rfl) row.entry_reading moving
  have count : enter + (row.image.traversal.crossings + -leave) = row.source.traversal.crossings :=
    (Int.add_assoc enter row.image.traversal.crossings (-leave)).symm.trans
      (Path.Branch.product_phase_crossings row.phaseBranch row.sourceBranch row.product)
  exact Eq.ndrec (motive := fun count : Int => Reading row.corrected first last period.1 count) corrected count

/-- Compare the corrected chart head with the exact original native observation.

Both comparisons read the same original anchors, period and independent
source crossing count. Their common endpoint expression identifies the
corrected head with the supplied native programme without computing a
new source observation.
-/
def equivalent (row : Passage reference period first last native) :
    NamedEquivalent row.corrected.name native.output.name :=
  row.reading.trans row.nativeReading.symm

end Passage

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Chart

end
