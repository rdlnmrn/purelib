module

public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Triple.Frame
public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Triple.Sample
public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Collar.Order
import Purelib.Data.Fin.Product.Code
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # Restrict an actual triple resolution to its paid original collar

The original readings and owners remain fixed. The local triple uses the
strict orders of the actual lower and upper collar directions, retains
the signs read from the original pair occurrences, and compares the
same interpolated direction at the translated parameter.
-/

namespace Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Coordinates.Rotation (rotate)
open Purelib.Data.Fin.Product
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Rotation
open Purelib.Topology.Knot.Braid (CrossingSign)

variable {count : Nat} {boxes : Fin count → Box} {first last : Rational} {events : Events boxes first last}
  {left middle right : Fin count}

/-- A paid collar parameter has a literal affine unit-coordinate readback. -/
private theorem Block.normalize (block : Block events) {original : Rational}
    (inside : block.interval.Contains original) :
    let width := block.interval.upper - block.interval.lower
    let localTime := (original - block.interval.lower) / width
    (0 ≤ localTime ∧ localTime ≤ 1) ∧ interpolate block.interval.lower block.interval.upper localTime = original := by
  let width := block.interval.upper - block.interval.lower
  have positive : 0 < width := Arithmetic.sub_pos_direct block.proper
  let localTime := (original - block.interval.lower) / width
  have nonnegative : 0 ≤ original - block.interval.lower := Arithmetic.sub_nonneg_direct inside.1
  have bounded : original - block.interval.lower ≤ width :=
    Arithmetic.sub_le_sub_direct inside.2 le_rfl
  have cancelled := Fraction.Field.div_mul_cancel_of_ne (original - block.interval.lower) width positive.ne'
  have zeroLe : 0 ≤ localTime := by
    apply (Field.le_div_iff_pos positive).mpr
    exact (show (0 : Rational) * width = 0 by ring1).le.trans nonnegative
  have oneLe : localTime ≤ 1 := by
    apply (Field.div_le_iff_pos positive).mpr
    exact bounded.trans_eq (by ring1)
  refine ⟨⟨zeroLe, oneLe⟩, ?_⟩
  change block.interval.lower + localTime * width = original
  rw [show localTime * width = original - block.interval.lower from cancelled]
  ring1

/-- An original forward pair tied inside the collar has that forward order at the actual lower cut. -/
private theorem Block.before_tie (block : Block events) {a b : Fin count} {time : Rational}
    (inside : block.interval.Contains time) (original : Before first (boxes a) (boxes b))
    {x y : Canonical} (inA : (boxes a).Contains x) (inB : (boxes b).Contains y)
    (tie : (rotate (interpolate first last time) x).re = (rotate (interpolate first last time) y).re) :
    Before (interpolate first last block.interval.lower) (boxes a) (boxes b) := by
  let pair := Code.encodePair (a, b)
  have start : Before first (boxes (Code.left pair)) (boxes (Code.right pair)) := by
    unfold pair
    rw [Code.left_encode, Code.right_encode]
    exact original
  have leftInside : (boxes (Code.left pair)).Contains x := by
    unfold pair
    rw [Code.left_encode]
    exact inA
  have rightInside : (boxes (Code.right pair)).Contains y := by
    unfold pair
    rw [Code.right_encode]
    exact inB
  have active := block.mem_indices_of_tie start inside leftInside rightInside tie
  obtain ⟨crossing, found⟩ := block.crossing_of_mem active
  have endpoint := (block.crossing_endpoints found active).1
  unfold pair at endpoint
  rw [Code.left_encode, Code.right_encode] at endpoint
  exact endpoint

/-- Two inverted-pair records for the same actual tie must read the same signed height. -/
private theorem Crossing.sign_of_common_tie {localFirst localLast slope : Rational} {a b : Box}
    (original : Crossing first last a b) (localEvent : Crossing localFirst localLast a b)
    {x y : Canonical} (inA : a.Contains x) (inB : b.Contains y)
    (tie : (rotate slope x).re = (rotate slope y).re) : localEvent.sign = original.sign := by
  have was := original.height_at_tie inA inB tie
  have now := localEvent.height_at_tie inA inB tie
  cases before : original.sign <;> cases after : localEvent.sign
  · rfl
  · rw [before] at was
    rw [after] at now
    exact (was.2 now.le).elim
  · rw [before] at was
    rw [after] at now
    exact (was.2 now.le).elim
  · rfl

set_option genInjectivity false in
/-- The exact local triple on the actual original collar, retaining its original frame and readback. -/
public structure FrameTriple.InCollar (frame : FrameTriple boxes first last events left middle right)
    (block : Block events) (orders : Orders boxes first last) where
  /-- The actual same-owner triple over the two strict collar directions. -/
  localFrame : FrameTriple boxes (interpolate first last block.interval.lower)
    (interpolate first last block.interval.upper) (prepare (block.orders orders)) left middle right
  /-- The local time reads the exact original affine parameter. -/
  time_eq : interpolate block.interval.lower block.interval.upper localFrame.tie.time = frame.tie.time
  /-- The unchanged original left reading. -/
  left_eq : localFrame.tie.leftReading = frame.tie.leftReading
  /-- The unchanged original middle reading. -/
  middle_eq : localFrame.tie.middleReading = frame.tie.middleReading
  /-- The unchanged original right reading. -/
  right_eq : localFrame.tie.rightReading = frame.tie.rightReading
  /-- The signed left-middle event still reads the original crossing sign. -/
  leftMiddle_sign : localFrame.tie.leftMiddle.sign = frame.tie.leftMiddle.sign
  /-- The signed outer event still reads the original crossing sign. -/
  leftRight_sign : localFrame.tie.leftRight.sign = frame.tie.leftRight.sign
  /-- The signed middle-right event still reads the original crossing sign. -/
  middleRight_sign : localFrame.tie.middleRight.sign = frame.tie.middleRight.sign

/-- Restrict an original triple to its same actual root frame and its paid rational collar. -/
public def FrameTriple.inCollar (frame : FrameTriple boxes first last events left middle right)
    (block : Block events) (orders : Orders boxes first last)
    (inside : block.interval.Contains frame.tie.time) : frame.InCollar block orders := by
  let start := interpolate first last block.interval.lower
  let finish := interpolate first last block.interval.upper
  let time := (frame.tie.time - block.interval.lower) / (block.interval.upper - block.interval.lower)
  have paid := block.normalize inside
  have slope : interpolate start finish time = interpolate first last frame.tie.time :=
    (interpolate_between first last block.interval.lower block.interval.upper time).trans
      (congrArg (interpolate first last) paid.2)
  let a := frame.tie.leftReading
  let b := frame.tie.middleReading
  let c := frame.tie.rightReading
  have inner : Before start (boxes left) (boxes middle) :=
    block.before_tie inside frame.tie.leftMiddle.inversion.initial a.property b.property frame.tie.leftTie
  have outer : Before start (boxes left) (boxes right) :=
    block.before_tie inside frame.tie.leftRight.inversion.initial a.property c.property
      (frame.tie.leftTie.trans frame.tie.rightTie)
  have later : Before start (boxes middle) (boxes right) :=
    block.before_tie inside frame.tie.middleRight.inversion.initial b.property c.property frame.tie.rightTie
  have firstTie : (rotate (interpolate start finish time) a.val).re =
      (rotate (interpolate start finish time) b.val).re := by
    rw [slope]
    exact frame.tie.leftTie
  have lastTie : (rotate (interpolate start finish time) b.val).re =
      (rotate (interpolate start finish time) c.val).re := by
    rw [slope]
    exact frame.tie.rightTie
  let localEvents := prepare (block.orders orders)
  let localFrame := FrameTriple.ofReadings localEvents inner outer later paid.1 a b c
    frame.tie.middleRoom firstTie lastTie
  have reads := FrameTriple.ofReadings_sample localEvents inner outer later paid.1 a b c frame.tie.middleRoom
    firstTie lastTie
  exact ⟨localFrame, (congrArg (interpolate block.interval.lower block.interval.upper) reads.2.2.2).trans paid.2,
    reads.1, reads.2.1, reads.2.2.1,
    frame.tie.leftMiddle.sign_of_common_tie localFrame.tie.leftMiddle a.property b.property frame.tie.leftTie,
    frame.tie.leftRight.sign_of_common_tie localFrame.tie.leftRight a.property c.property
      (frame.tie.leftTie.trans frame.tie.rightTie),
    frame.tie.middleRight.sign_of_common_tie localFrame.tie.middleRight b.property c.property frame.tie.rightTie⟩

namespace FrameTriple.InCollar

variable {frame : FrameTriple boxes first last events left middle right}
  {block : Block events} {orders : Orders boxes first last}

/-- Check actual outside pairs at the two literal collar cuts, retaining the first unquiet original pair. -/
public def checkQuiet (_located : frame.InCollar block orders) :
    Purelib.Data.Fin.Check (FrameTriple.Quiet boxes (interpolate first last block.interval.lower)
      (interpolate first last block.interval.upper) left middle right) :=
  FrameTriple.checkQuiet boxes _ _ left middle right

/-- The exact finite quiet-pair result admits the existing geometric Artin comparison on this collar. -/
public theorem isolated (located : frame.InCollar block orders)
    (quiet : ∀ pair, FrameTriple.Quiet boxes (interpolate first last block.interval.lower)
      (interpolate first last block.interval.upper) left middle right pair) :
    located.localFrame.Isolated :=
  ⟨block.orders orders, quiet⟩

/-- A collar with no outside active pair pays the complete existing geometric isolation test. -/
public theorem isolated_of_active (located : frame.InCollar block orders)
    (internal : ∀ pair ∈ block.indices,
      ¬ (FrameTriple.Outside left middle right (Code.left pair) ∨
        FrameTriple.Outside left middle right (Code.right pair))) : located.localFrame.Isolated := by
  refine located.isolated ?_
  intro pair outside initial
  let a := Code.left pair
  let b := Code.right pair
  have different : a ≠ b := by
    intro same
    have impossible : Before (interpolate first last block.interval.lower) (boxes a) (boxes a) :=
      Eq.mpr (congrArg (fun label => Before (interpolate first last block.interval.lower)
        (boxes a) (boxes label)) same) initial
    exact impossible.not_reverse impossible
  have absent {x y : Fin count}
      (outside : FrameTriple.Outside left middle right x ∨ FrameTriple.Outside left middle right y) :
      Code.encodePair (x, y) ∉ block.indices := by
    intro active
    have impossible := internal (Code.encodePair (x, y)) active
    rw [Code.left_encode, Code.right_encode] at impossible
    exact impossible outside
  rcases block.quiet_order orders different (absent outside) (absent (outside.elim Or.inr Or.inl)) with
      same | reversed
  · exact same ⟨block.interval.valid, le_rfl⟩
  · exact (initial.not_reverse (reversed ⟨le_rfl, block.interval.valid⟩)).elim

/-- The original finite quiet-pair predicate of the two literal collar cuts. -/
public abbrev Quiet (_located : frame.InCollar block orders) :=
  FrameTriple.Quiet boxes (interpolate first last block.interval.lower)
    (interpolate first last block.interval.upper) left middle right

/-- A successful quiet check pays the existing signed comparison of the two actual resolutions.

The unsuccessful branch keeps the rejected original pair and its failed
comparison in the checked input.
-/
@[expose] public def Readback (located : frame.InCollar block orders)
    (checked : Purelib.Data.Fin.Check located.Quiet) : Type :=
  match checked with
  | .valid quiet =>
      let isolated := located.isolated quiet
      PLift (Purelib.Topology.Knot.Braid.Artin.Equivalent
        (located.localFrame.leftWord isolated) (located.localFrame.rightWord isolated))
  | .invalid _ _ => Unit

/-- Read the original signed Artin comparison at a successful checked quiet result. -/
public def readback (located : frame.InCollar block orders) :
    (checked : Purelib.Data.Fin.Check located.Quiet) → located.Readback checked
  | .valid quiet => ⟨located.localFrame.words_artin (located.isolated quiet)⟩
  | .invalid _ _ => ()

/-- The retained finite quiet result and the geometric comparison when that result succeeds. -/
public abbrev Comparison (located : frame.InCollar block orders) :=
  (checked : Purelib.Data.Fin.Check located.Quiet) × located.Readback checked

/-- Execute the actual outside-pair check and read its original geometric comparison when paid. -/
public def compare (located : frame.InCollar block orders) : located.Comparison :=
  let checked := located.checkQuiet
  ⟨checked, located.readback checked⟩

/-- Read the two original resolution words from an already paid quiet comparison. -/
public def Comparison.words? {located : frame.InCollar block orders} (comparison : located.Comparison) :
    Option (Purelib.Topology.Knot.Braid.Word count × Purelib.Topology.Knot.Braid.Word count) :=
  match comparison.1 with
  | .invalid _ _ => none
  | .valid quiet =>
    let isolated := located.isolated quiet
    some (located.localFrame.leftWord isolated, located.localFrame.rightWord isolated)

end FrameTriple.InCollar

set_option genInjectivity false in
/-- The rational representative ties three specified original sample streams and resolves on their paid collar. -/
public structure FrameTriple.PhaseResolution (block : Block events) (orders : Orders boxes first last)
    (left middle right : Fin count) (samples : Fin count → Nat → Canonical) (outerTime : Nat → Rational)
    (leftMiddleSign leftRightSign middleRightSign : CrossingSign) where
  /-- The common original sample stage paid by the exact phase comparison. -/
  stage : Nat
  /-- The explicit horizontal correction of the original middle sample. -/
  correction : Rational
  /-- The rational triple on the exact original owner frame. -/
  frame : FrameTriple boxes first last events left middle right
  /-- The first original sample stays fixed. -/
  left_eq : frame.tie.leftReading.val = samples left stage
  /-- The middle sample carries exactly its displayed horizontal correction. -/
  middle_eq : frame.tie.middleReading.val = shiftReal (samples middle stage) correction
  /-- The last original sample stays fixed. -/
  right_eq : frame.tie.rightReading.val = samples right stage
  /-- The common parameter is the exact sampled phase of the original outer pair. -/
  time_eq : frame.tie.time = outerTime stage
  /-- Each pair keeps the original selected height sign. -/
  signs : frame.tie.leftMiddle.sign = leftMiddleSign ∧ frame.tie.leftRight.sign = leftRightSign ∧
    frame.tie.middleRight.sign = middleRightSign
  /-- The same rational triple restricted to its actual paid collar. -/
  located : frame.InCollar block orders

/-- Resolve the actual original samples over their paid collar with the same three signed occurrences. -/
public def FrameTriple.resolveSamples (block : Block events) (orders : Orders boxes first last)
    {outerBox : Box} {a aOuter b c : AlgebraicReading}
    {ab : Crossing first last (boxes left) (boxes middle)}
    {ac : Crossing first last outerBox (boxes right)}
    (inner : ab.Phase a b) (outer : ac.Phase aOuter c) (sample : TripleSample inner outer)
    (startOuter : Before first (boxes left) (boxes right))
    (startFinal : Before first (boxes middle) (boxes right)) (finalSign : CrossingSign)
    (finalSign_eq : finalSign = if first < last then .negative else .positive)
    (inside : block.interval.Contains (outer.source.sample sample.stage).re)
    (samples : Fin count → Nat → Canonical)
    (readLeft : ∀ stage, a.sample stage = samples left stage)
    (readMiddle : ∀ stage, b.sample stage = samples middle stage)
    (readRight : ∀ stage, c.sample stage = samples right stage) :
    FrameTriple.PhaseResolution block orders left middle right samples (fun stage => (outer.source.sample stage).re)
      ab.sign ac.sign finalSign := by
  let aPoint : {point : Canonical // (boxes left).Contains point} :=
    ⟨a.sample sample.stage, inner.leftInside sample.stage⟩
  let bPoint : {point : Canonical // (boxes middle).Contains point} :=
    ⟨shiftReal (b.sample sample.stage) sample.offset, sample.inside⟩
  let cPoint : {point : Canonical // (boxes right).Contains point} :=
    ⟨c.sample sample.stage, outer.rightInside sample.stage⟩
  let lastTie := sample.innerTie.symm.trans sample.outerTie
  let unit := block.unit inside
  let frame := FrameTriple.ofReadings events ab.inversion.initial startOuter startFinal unit aPoint bPoint cPoint
    sample.room sample.innerTie lastTie
  have retained := FrameTriple.ofReadings_sample events ab.inversion.initial startOuter startFinal unit
    aPoint bPoint cPoint sample.room sample.innerTie lastTie
  have inCollar : block.interval.Contains frame.tie.time := retained.2.2.2.symm ▸ inside
  refine ⟨sample.stage, sample.offset, frame, (congrArg Subtype.val retained.1).trans (readLeft _),
    (congrArg Subtype.val retained.2.1).trans (congrArg (fun point => shiftReal point sample.offset) (readMiddle _)),
    (congrArg Subtype.val retained.2.2.1).trans (readRight _), retained.2.2.2, ?_, frame.inCollar block orders inCollar⟩
  exact ⟨frame.tie.leftMiddle.sign_eq.trans ab.sign_eq.symm,
    frame.tie.leftRight.sign_eq.trans ac.sign_eq.symm, frame.tie.middleRight.sign_eq.trans finalSign_eq.symm⟩

end Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange
