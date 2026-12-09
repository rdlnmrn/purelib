module

public import Purelib.Curves.Superelliptic.Charts.Linear.FaceCone.ChartPath
import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.ContactIncidence.Ordinate
import Purelib.Data.Fin
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Geometry.Rational.Box.Square.Sphere
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Tactic.Ring
import Purelib.Topology.Surface.Triangulation.Corner

/-!
# Deform a retained native chart path through its signed radial model

Three fixed restrictions preserve the entire supplied time program. The
model enters the first corner radially, changes only the inner clock at
radial zero, and leaves by the other original radial edge. Both adjoining
pieces keep the same moving contact at every deformation scale.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.ChartPath.Piece

open Purelib.Data.Fin (cases_induction)
open Purelib.Data.Rat
open Purelib.Data.Rat.Interval.ConvexCombination
open Purelib.Geometry.Projective.Line (Proj)
open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Triangulation (Corner)
open ContactSlide (interpolate interpolateClocks)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}
  {saved : LinearCharts curve degree} {first middle last : Contact}

/-- The four bounded original times of the three oriented restrictions. -/
private def cut (position : Fin 4) : UnitParameter :=
  if position.val = 0 then ⟨0, by decide, by decide⟩
  else if position.val = 1 then ⟨1 / 4, by decide, by decide⟩
  else if position.val = 2 then ⟨1 / 2, by decide, by decide⟩
  else ⟨1, by decide, by decide⟩

/-- Read the exact original time inside each successive whole restriction. -/
def sourceTime (part : Fin 3) (time : UnitParameter) : UnitParameter :=
  interpolate (cut part.castSucc) (cut part.succ) time

/-- The first restriction starts at the original zero time. -/
theorem sourceTime_first : sourceTime 0 ⟨0, by decide, by decide⟩ = ⟨0, by decide, by decide⟩ :=
  ContactSlide.interpolate_zero _ _

/-- The final restriction ends at the original full time. -/
theorem sourceTime_last : sourceTime 2 ⟨1, by decide, by decide⟩ = ⟨1, by decide, by decide⟩ :=
  ContactSlide.interpolate_one _ _

/-- Successive restrictions share the original cut, with their own last and first local clocks. -/
theorem sourceTime_join (side : Fin 2) :
    sourceTime side.castSucc ⟨1, by decide, by decide⟩ = sourceTime side.succ ⟨0, by decide, by decide⟩ :=
  (ContactSlide.interpolate_one _ _).trans (ContactSlide.interpolate_zero _ _).symm

/-- Each actual restriction is affine in its two displayed original times. -/
theorem sourceTime_affine (part : Fin 3) (time : UnitParameter) :
    sourceTime part time = interpolate (sourceTime part ⟨0, by decide, by decide⟩)
      (sourceTime part ⟨1, by decide, by decide⟩) time := by
  unfold sourceTime
  rewrite [ContactSlide.interpolate_zero, ContactSlide.interpolate_one]
  rfl

/-- Recover the local restriction time of a supplied point in one directed cut interval. -/
private def restrictTime (part : Fin 3) (time : UnitParameter)
    (inside : (cut part.castSucc).val ≤ time.val ∧ time.val ≤ (cut part.succ).val) :
    {parameter : UnitParameter // sourceTime part parameter = time} :=
  let first := (cut part.castSucc).val
  let last := (cut part.succ).val
  let between := (between_endpoints_iff first last time.val).mpr (.inl inside)
  let parameter : UnitParameter := ⟨segmentParameter first last time.val, segmentParameter_bounds first last time.val
    between⟩
  ⟨parameter, Subtype.ext (segmentParameter_interpolates first last time.val between)⟩

/-- Every original native time occurs in the three retained restrictions.

The finite selector keeps the exact original rational time. At a shared
cut it picks the preceding restriction, whose last time is the same as
the next restriction's first time.
-/
def locateTime (time : UnitParameter) : {value : Fin 3 × UnitParameter // sourceTime value.1 value.2 = time} := by
  by_cases first : time.val ≤ (cut 1).val
  · let parameter := restrictTime 0 time ⟨time.property.1, first⟩
    exact ⟨(0, parameter.val), parameter.property⟩
  · have following := (Fraction.Order.Arithmetic.lt_of_not_ge_direct first).le
    by_cases second : time.val ≤ (cut 2).val
    · let parameter := restrictTime 1 time ⟨following, second⟩
      exact ⟨(1, parameter.val), parameter.property⟩
    · let parameter := restrictTime 2 time
        ⟨(Fraction.Order.Arithmetic.lt_of_not_ge_direct second).le, time.property.2⟩
      exact ⟨(2, parameter.val), parameter.property⟩

/-- The first contact anchor's original local choice of both clocks. -/
private def enteringAnchor (piece : Piece saved first last) : UnitParameter × UnitParameter :=
  pairClocks first.1 piece.entering ⟨0, by decide, by decide⟩

/-- The last contact anchor's original local choice of both clocks. -/
private def leavingAnchor (piece : Piece saved first last) : UnitParameter × UnitParameter :=
  pairClocks last.1 piece.leaving ⟨0, by decide, by decide⟩

/-- Read the entering radial piece, the collapsed middle piece, and the leaving radial piece. -/
def modelClocks (piece : Piece saved first last) (part : Fin 3) (time : UnitParameter) :
    UnitParameter × UnitParameter :=
  let start := piece.enteringAnchor
  let finish := piece.leavingAnchor
  let zero : UnitParameter := ⟨0, by decide, by decide⟩
  if part.val = 0 then (interpolate start.1 zero time, start.2)
  else if part.val = 1 then (zero, interpolate start.2 finish.2 time)
  else (interpolate zero finish.1 time, finish.2)

/-- The model's three pieces join in their actual two local clocks. -/
theorem modelClocks_join (piece : Piece saved first last) (side : Fin 2) :
    piece.modelClocks side.castSucc ⟨1, by decide, by decide⟩ =
      piece.modelClocks side.succ ⟨0, by decide, by decide⟩ := by
  refine cases_induction ?_ (fun following => ?_) side
  · exact Prod.ext (ContactSlide.interpolate_one _ _) (ContactSlide.interpolate_zero _ _).symm
  · refine cases_induction ?_ (fun empty => ?_) following
    · exact Prod.ext (ContactSlide.interpolate_zero _ _).symm (ContactSlide.interpolate_one _ _)
    · exact (Nat.not_lt_zero _ empty.isLt).elim

/-- Each model piece is affine in its two original local clock coordinates. -/
theorem modelClocks_affine (piece : Piece saved first last) (part : Fin 3) (time : UnitParameter) :
    piece.modelClocks part time = interpolateClocks (piece.modelClocks part ⟨0, by decide, by decide⟩)
      (piece.modelClocks part ⟨1, by decide, by decide⟩) time := by
  let start := piece.enteringAnchor
  let finish := piece.leavingAnchor
  let zero : UnitParameter := ⟨0, by decide, by decide⟩
  let one : UnitParameter := ⟨1, by decide, by decide⟩
  refine cases_induction ?_ (fun following => ?_) part
  · change (interpolate start.1 zero time, start.2) = interpolateClocks
      (interpolate start.1 zero zero, start.2) (interpolate start.1 zero one, start.2) time
    rewrite [ContactSlide.interpolate_zero, ContactSlide.interpolate_one]
    exact Prod.ext rfl (ContactSlide.interpolate_self _ _).symm
  · refine cases_induction ?_ (fun remaining => ?_) following
    · change (zero, interpolate start.2 finish.2 time) = interpolateClocks
        (zero, interpolate start.2 finish.2 zero) (zero, interpolate start.2 finish.2 one) time
      rewrite [ContactSlide.interpolate_zero, ContactSlide.interpolate_one]
      exact Prod.ext (ContactSlide.interpolate_self _ _).symm rfl
    · refine cases_induction ?_ (fun empty => ?_) remaining
      · change (interpolate zero finish.1 time, finish.2) = interpolateClocks
          (interpolate zero finish.1 zero, finish.2) (interpolate zero finish.1 one, finish.2) time
        rewrite [ContactSlide.interpolate_zero, ContactSlide.interpolate_one]
        exact Prod.ext rfl (ContactSlide.interpolate_self _ _).symm
      · exact (Nat.not_lt_zero _ empty.isLt).elim

/-- The middle piece always reads the original first vertex, including the true reciprocal apex. -/
theorem model_middle (piece : Piece saved first last) (time : UnitParameter) :
    saved.faceOrdinate piece.face (piece.modelClocks 1 time) =
      saved.faceOrdinate piece.face (⟨0, by decide, by decide⟩, ⟨0, by decide, by decide⟩) :=
  FaceCone.radialZero_ordinate saved piece.face _ _

/-- The two local side endpoints at each actual corner have the same radial-zero possibility. -/
private theorem sideAnchorClocks (side : Fin 3) (reversed : Bool) :
    let zero : UnitParameter := ⟨0, by decide, by decide⟩
    let one : UnitParameter := ⟨1, by decide, by decide⟩
    let position := if reversed then Corner.nextPosition side else side
    let clocks := sideClocks side (if reversed then reverseTime zero else zero)
    (position = 0 → clocks.1 = zero) ∧ (position = 1 → clocks = (one, zero)) ∧
      (position = 2 → clocks = (one, one)) := by
  revert side reversed
  decide

/-- Read the anchor's actual original local clock pair at its retained corner position. -/
private theorem anchorClockCases (pair : Sphere.SidePair) (reversed : Bool) :
    let zero : UnitParameter := ⟨0, by decide, by decide⟩
    let one : UnitParameter := ⟨1, by decide, by decide⟩
    let position := ContactSlide.anchorPosition pair reversed
    let clocks := pairClocks pair reversed zero
    (position = 0 → clocks.1 = zero) ∧ (position = 1 → clocks = (one, zero)) ∧
      (position = 2 → clocks = (one, one)) := by
  let zero : UnitParameter := ⟨0, by decide, by decide⟩
  let one : UnitParameter := ⟨1, by decide, by decide⟩
  let position := ContactSlide.anchorPosition pair reversed
  change (position = 0 → (pairClocks pair reversed zero).1 = zero) ∧
    (position = 1 → pairClocks pair reversed zero = (one, zero)) ∧
    (position = 2 → pairClocks pair reversed zero = (one, one))
  rw [pairClocks_eq]
  exact sideAnchorClocks (Sphere.pairOccurrence pair reversed).2 reversed

/-- Zero-to-unit interpolation uses the supplied native time itself. -/
private theorem unitInterpolate (time : UnitParameter) :
    interpolate ⟨0, by decide, by decide⟩ ⟨1, by decide, by decide⟩ time = time := by
  apply Subtype.ext
  change 0 + time.val * (1 - 0) = time.val
  ring1

/-- Reversing the time also swaps the two original interpolation endpoints. -/
private theorem interpolate_swap (first last time : UnitParameter) :
    interpolate first last time = interpolate last first (reverseTime time) := by
  apply Subtype.ext
  change first.val + time.val * (last.val - first.val) = last.val + (1 - time.val) * (first.val - last.val)
  ring1

/-- The entire radial model follows the same signed native edge as its retained route word. -/
private theorem anchorRadial_ordinate (saved : LinearCharts curve degree) (face : Fin 6)
    (pair : Sphere.SidePair) (reversed : Bool) (time : UnitParameter) :
    let zero : UnitParameter := ⟨0, by decide, by decide⟩
    let anchor := pairClocks pair reversed zero
    saved.faceOrdinate face (interpolate zero anchor.1 time, anchor.2) =
      saved.faceOrdinate face (RadialRoute.clocks (ContactSlide.anchorPosition pair reversed) time) := by
  let zero : UnitParameter := ⟨0, by decide, by decide⟩
  let one : UnitParameter := ⟨1, by decide, by decide⟩
  let anchor := pairClocks pair reversed zero
  let position := ContactSlide.anchorPosition pair reversed
  have form := anchorClockCases pair reversed
  change saved.faceOrdinate face (interpolate zero anchor.1 time, anchor.2) =
    saved.faceOrdinate face (RadialRoute.clocks position time)
  have read := Corner.cyclic_positions (0 : Fin 3) position
  have second : Corner.nextPosition (0 : Fin 3) = 1 := rfl
  have third : Corner.previousPosition (0 : Fin 3) = 2 := rfl
  rw [second, third] at read
  rcases read with atFirst | atSecond | atThird
  · rw [atFirst]
    have fixed : interpolate zero anchor.1 time = zero :=
      (congrArg (fun last => interpolate zero last time) (form.1 atFirst)).trans
        (ContactSlide.interpolate_self zero time)
    exact (congrArg (fun radial => saved.faceOrdinate face (radial, anchor.2)) fixed).trans
      (FaceCone.radialZero_ordinate saved face anchor.2 zero)
  · rw [atSecond]
    have fixed : anchor = (one, zero) := form.2.1 atSecond
    exact (congrArg (fun value : UnitParameter × UnitParameter =>
      saved.faceOrdinate face (interpolate zero value.1 time, value.2)) fixed).trans
        (congrArg (fun radial => saved.faceOrdinate face (radial, zero)) (unitInterpolate time))
  · rw [atThird]
    have fixed : anchor = (one, one) := form.2.2 atThird
    exact (congrArg (fun value : UnitParameter × UnitParameter =>
      saved.faceOrdinate face (interpolate zero value.1 time, value.2)) fixed).trans
        (congrArg (fun radial => saved.faceOrdinate face (radial, one))
          ((unitInterpolate time).trans (reverseTime_reverseTime time).symm))

/-- The entering part is the reverse of the actual first-to-anchor signed native side. -/
theorem model_entering (piece : Piece saved first last) (time : UnitParameter) :
    saved.faceOrdinate piece.face (piece.modelClocks 0 time) = saved.faceOrdinate piece.face
      (RadialRoute.clocks (ContactSlide.anchorPosition first.1 piece.entering) (reverseTime time)) :=
  (congrArg (fun radial => saved.faceOrdinate piece.face (radial, piece.enteringAnchor.2))
    (interpolate_swap piece.enteringAnchor.1 ⟨0, by decide, by decide⟩ time)).trans
      (anchorRadial_ordinate saved piece.face first.1 piece.entering (reverseTime time))

/-- The leaving part is the original first-to-anchor signed native side. -/
theorem model_leaving (piece : Piece saved first last) (time : UnitParameter) :
    saved.faceOrdinate piece.face (piece.modelClocks 2 time) = saved.faceOrdinate piece.face
      (RadialRoute.clocks (ContactSlide.anchorPosition last.1 piece.leaving) time) :=
  anchorRadial_ordinate saved piece.face last.1 piece.leaving time

/-- Interpolate inside the supplied face between the radial model and the original restricted path. -/
def deformedClocks (piece : Piece saved first last) (part : Fin 3) (scale time : UnitParameter) :
    UnitParameter × UnitParameter :=
  interpolateClocks (piece.modelClocks part time) (piece.clocks (sourceTime part time)) scale

/-- The two original native clock pairs determine the deformed query by unit interpolation. -/
theorem deformedClocks_eq (piece : Piece saved first last) (part : Fin 3) (scale time : UnitParameter) :
    piece.deformedClocks part scale time =
      interpolateClocks (piece.modelClocks part time) (piece.clocks (sourceTime part time)) scale := (rfl)

/-- At full scale the same original clock program is read throughout each restriction. -/
theorem deformedClocks_one (piece : Piece saved first last) (part : Fin 3) (time : UnitParameter) :
    piece.deformedClocks part ⟨1, by decide, by decide⟩ time = piece.clocks (sourceTime part time) :=
  ContactSlide.interpolateClocks_one _ _

/-- At zero scale the original radial route supplies the same full three-piece model. -/
theorem deformedClocks_zero (piece : Piece saved first last) (part : Fin 3) (time : UnitParameter) :
    piece.deformedClocks part ⟨0, by decide, by decide⟩ time = piece.modelClocks part time :=
  ContactSlide.interpolateClocks_zero _ _

/-- The supplied path restrictions stay joined at every scale inside their original face. -/
theorem deformedClocks_join (piece : Piece saved first last) (side : Fin 2) (scale : UnitParameter) :
    piece.deformedClocks side.castSucc scale ⟨1, by decide, by decide⟩ =
      piece.deformedClocks side.succ scale ⟨0, by decide, by decide⟩ :=
  congrArg₂ (fun model source => interpolateClocks model source scale)
    (piece.modelClocks_join side) (congrArg piece.clocks (sourceTime_join side))

/-- Read the actual original face query on both native clocks of a deformation.

Full scale returns the same original query at the restricted native time.
Other scales use the original face's own preparation on the varied clocks.
-/
def prepareDeformed (saved : LinearCharts curve degree) (piece : Piece saved first last)
    (part : Fin 3) (scale time : UnitParameter) :
    saved.FaceQuery piece.face (piece.deformedClocks part scale time).1 (piece.deformedClocks part scale time).2 :=
  if original : scale = ⟨1, by decide, by decide⟩ then
    let same := (congrArg (fun actual => piece.deformedClocks part actual time) original).trans
      (piece.deformedClocks_one part time)
    Eq.mpr (congrArg (fun actual : UnitParameter × UnitParameter => saved.FaceQuery piece.face actual.1 actual.2) same)
      (piece.reading (sourceTime part time))
  else
    let actual := piece.deformedClocks part scale time
    saved.prepareFace piece.face actual.1 actual.2

/-- The full-scale query is the same retained original reading after its exact clock transport. -/
theorem prepareDeformed_one_reading (piece : Piece saved first last) (part : Fin 3) (time : UnitParameter) :
    Eq.mp (congrArg (fun actual : UnitParameter × UnitParameter => saved.FaceQuery piece.face actual.1 actual.2)
      (piece.deformedClocks_one part time)) (prepareDeformed saved piece part ⟨1, by decide, by decide⟩ time) =
      piece.reading (sourceTime part time) := by
  unfold prepareDeformed
  rw [dite_eq_left rfl]
  have restore {first last : Type 1} (same : first = last) (reading : last) :
      Eq.mp same (Eq.mpr same reading) = reading := by
    cases same
    rfl
  exact restore _ _

/-- Full-scale preparation reads the same physical point as the retained original query at that exact time. -/
theorem prepareDeformed_one (piece : Piece saved first last) (part : Fin 3) (time : UnitParameter) :
    (prepareDeformed saved piece part ⟨1, by decide, by decide⟩ time).ordinate =
      (piece.reading (sourceTime part time)).ordinate :=
  (prepareDeformed saved piece part ⟨1, by decide, by decide⟩ time).ordinate_eq.trans
    ((congrArg (saved.faceOrdinate piece.face) (piece.deformedClocks_one part time)).trans
      (piece.reading (sourceTime part time)).ordinate_eq.symm)

/-- The first deformed query follows the supplied contact at its original local sign. -/
theorem deformedClocks_first (piece : Piece saved first last) (scale : UnitParameter) :
    piece.deformedClocks 0 scale ⟨0, by decide, by decide⟩ =
      pairClocks first.1 piece.entering (ContactSlide.timeAt first.2 scale) := by
  have model : piece.modelClocks 0 ⟨0, by decide, by decide⟩ = piece.enteringAnchor :=
    Prod.ext (ContactSlide.interpolate_zero _ _) rfl
  have reading := (congrArg piece.clocks sourceTime_first).trans piece.clocks_zero
  exact (congrArg₂ (fun model source => interpolateClocks model source scale) model reading).trans
    (ContactSlide.pairClocks_interpolate first.1 piece.entering first.2 scale)

/-- The last deformed query follows the supplied contact at its own original local sign. -/
theorem deformedClocks_last (piece : Piece saved first last) (scale : UnitParameter) :
    piece.deformedClocks 2 scale ⟨1, by decide, by decide⟩ =
      pairClocks last.1 piece.leaving (ContactSlide.timeAt last.2 scale) := by
  have model : piece.modelClocks 2 ⟨1, by decide, by decide⟩ = piece.leavingAnchor :=
    Prod.ext (ContactSlide.interpolate_one _ _) rfl
  have reading := (congrArg piece.clocks sourceTime_last).trans piece.clocks_one
  exact (congrArg₂ (fun model source => interpolateClocks model source scale) model reading).trans
    (ContactSlide.pairClocks_interpolate last.1 piece.leaving last.2 scale)

/-- Both actual prepared pieces still read the same point at their shared moving contact.

The two readings stay at their own faces and clocks. Across the original
mate they agree by the projective side law, which also applies at infinity.
-/
theorem prepareDeformed_join (before : Piece saved first middle) (after : Piece saved middle last)
    (scale : UnitParameter) :
    (prepareDeformed saved before 2 scale ⟨1, by decide, by decide⟩).ordinate.Equivalent
      (prepareDeformed saved after 0 scale ⟨0, by decide, by decide⟩).ordinate := by
  let time := ContactSlide.timeAt middle.2 scale
  let ordinate := fun reversed : Bool => saved.faceOrdinate (Sphere.pairOccurrence middle.1 reversed).1
    (pairClocks middle.1 reversed time)
  have same (entering leaving : Bool) : (ordinate entering).Equivalent (ordinate leaving) := by
    cases entering <;> cases leaving
    · exact Proj.Equivalent.refl _
    · exact ContactSlide.ordinate saved middle.1 time
    · exact (ContactSlide.ordinate saved middle.1 time).symm
    · exact Proj.Equivalent.refl _
  have firstRead : (prepareDeformed saved before 2 scale ⟨1, by decide, by decide⟩).ordinate =
      ordinate before.leaving :=
    (prepareDeformed saved before 2 scale ⟨1, by decide, by decide⟩).ordinate_eq.trans
      (congrArg₂ saved.faceOrdinate before.leaving_face.symm (before.deformedClocks_last scale))
  have lastRead : (prepareDeformed saved after 0 scale ⟨0, by decide, by decide⟩).ordinate =
      ordinate after.entering :=
    (prepareDeformed saved after 0 scale ⟨0, by decide, by decide⟩).ordinate_eq.trans
      (congrArg₂ saved.faceOrdinate after.entering_face.symm (after.deformedClocks_first scale))
  exact Eq.mpr (congrArg₂ Proj.Equivalent firstRead lastRead) (same before.leaving after.entering)

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.ChartPath.Piece
