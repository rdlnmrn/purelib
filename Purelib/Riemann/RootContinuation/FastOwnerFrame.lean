module
import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Components.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
public import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Geometry.Rational.Box.Separation
import Purelib.Geometry.Rational.Box.Separation.Certificate
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
public import Purelib.Polynomial.Geometry.ClearPath
public import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Riemann.Paths.OwnerTraceReadings
import Purelib.Riemann.RootContinuation.CertifiedSquareRoot
public import Purelib.Riemann.RootContinuation.RootOwnerFrames
import Purelib.Riemann.RootContinuation.SquareRootReconditioning
import Purelib.Riemann.RootContinuation.SquareRootTrackEquivalence
import Purelib.Riemann.Topology.SquareRootContinuationChain
import Purelib.RootIsolation.SquareRoot.Clearance.QuadraticAxisElimination
public import Purelib.RootIsolation.SquareRoot.Grid.RootFrames
import Purelib.RootIsolation.State.WindingOne.Admission
import Purelib.RootIsolation.State.WindingOne.Basic
import Purelib.RootIsolation.Track.AdmissionAccelerated
import Purelib.RootIsolation.Track.Basic
import Purelib.RootIsolation.Track.Newton.Build

/-!
# Fast admission-certified square-root owner frames

Constructs a complete `RootOwnerFrames.OwnerFrame` for `z^2 - w` by proposing
two separated square boxes around `±√w` via rational Newton iteration,
certifying both boxes directly with `Admission.check`, and classifying queried
owners using `NearReference` proximity to `±√w` (with a total fallback to
`OwnerFrame.quadratic`).
-/

namespace Purelib.Riemann.RootContinuation.FastOwnerFrame

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_eq_canonical)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_sub_le_via)
open Purelib.Data.Rat.Fraction (Rational normalize)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box (largeSquareBox)
open Purelib.Riemann.Paths.OwnerTraceReadings (ownerName)
open Purelib.Riemann.RootContinuation.RootOwnerFrames (NameSelection OwnerFrame)
open Purelib.Riemann.Topology.SquareRootContinuationChain (Owner)
open Purelib.RootIsolation.SquareRoot.Clearance.QuadraticAxisElimination (quadraticAxisElimination)
open Purelib.RootIsolation.SquareRoot.Grid (RootFrames)
open Purelib.RootIsolation.State.WindingOne
open Purelib.RootIsolation.State.WindingOne.Basic (WindingOneState)
open Purelib.RootIsolation.Track.AdmissionAccelerated
  (accelerateByAdmission admissionData dyadicDenomPos roundToDenom tryFastRefine)
open Purelib.RootIsolation.Track.Basic (WindingOneTrack)

/-- Compute a quick rational approximation to `√q` for nonnegative `q` via `Nat.sqrt`. -/
private def sqrtRat (q : Rational) : Rational :=
  let numAbs := q.num.natAbs
  if numAbs = 0 then 0
  else
    let shift := (Nat.log2 q.den - Nat.log2 numAbs) / 2 + 16
    let scaled := (numAbs <<< (2 * shift)) / q.den
    let root := Nat.sqrt scaled
    let denom := dyadicDenomPos shift
    normalize ⟨(root : Int), denom.val, denom.property⟩

/-- Run Heron square-root refinement steps `s ← (s + w / s) / 2` rounded to `denom`. -/
private def heronSteps (w : Canonical) (denom : { d : Nat // 0 < d }) :
    Nat → Canonical → Canonical
  | 0, s => s
  | n + 1, s =>
      let ns := normSq s
      if ns = 0 then s
      else
        let invS : Canonical := ⟨s.re / ns, -s.im / ns⟩
        let quot : Canonical := w * invS
        let avg : Canonical := ⟨(s.re + quot.re) / 2, (s.im + quot.im) / 2⟩
        heronSteps w denom n ⟨roundToDenom avg.re denom, roundToDenom avg.im denom⟩

/-- Compute an accurate rational approximation to one square root of `w`. -/
public def approxSqrt (w : Canonical) : Canonical :=
  let r2 := w.re * w.re + w.im * w.im
  let r := sqrtRat r2
  let initial : Canonical :=
    if 0 ≤ w.re then
      let u := sqrtRat ((r + w.re) / 2)
      let v := if u = 0 then 0 else w.im / (2 * u)
      ⟨u, v⟩
    else
      let v0 := sqrtRat ((r - w.re) / 2)
      let v := if w.im < 0 then -v0 else v0
      let u := if v = 0 then 0 else w.im / (2 * v)
      ⟨u, v⟩
  let shift := (Nat.log2 r2.den - Nat.log2 r2.num.natAbs) / 2 + 24
  heronSteps w (dyadicDenomPos shift) 6 initial

/-- Any track whose initial box lies within `referenceNorm / 4` of `reference` satisfies `NearReference`. -/
private theorem nearReference_of_initial {parameter : Canonical} {ambient : Box}
    (track : WindingOneTrack (SquareRootReconditioning.rootPolynomial parameter) ambient)
    (reference : Canonical) (referenceNorm : Rational)
    (close : 2 * (Canonical.normSq (track.initial.box.anchor - reference) +
      track.initial.box.diagonalSq) ≤ referenceNorm / 4) :
    SquareRootTrackEquivalence.NearReference (CertifiedSquareRoot.approximation track) reference referenceNorm := by
  intro _ _ _ index _ _
  have inside : track.initial.box.Contains ((CertifiedSquareRoot.approximation track).sample index) := by
    have hsample := CertifiedSquareRoot.approximation_sample track index
    rw [hsample]
    exact (CoherentRoot.state_refines_of_le track (Nat.zero_le _)).contains
      (CoherentRoot.state track _).box.contains_anchor
  have toAnchor : Canonical.normSq ((CertifiedSquareRoot.approximation track).sample index -
      track.initial.box.anchor) ≤ track.initial.box.diagonalSq := by
    have bound := Box.normSq_sub_anchor_le inside
    simpa only [normSq_eq_canonical] using bound
  have triangle := normSq_sub_le_via ((CertifiedSquareRoot.approximation track).sample index)
    track.initial.box.anchor reference
  simp only [normSq_eq_canonical] at triangle
  have sumLe : Canonical.normSq ((CertifiedSquareRoot.approximation track).sample index -
        track.initial.box.anchor) +
      Canonical.normSq (track.initial.box.anchor - reference) ≤
        Canonical.normSq (track.initial.box.anchor - reference) + track.initial.box.diagonalSq := by
    have swapped := Arithmetic.add_le_add_right_direct toAnchor
      (Canonical.normSq (track.initial.box.anchor - reference))
    rw [Purelib.Data.Rat.Fraction.Field.add_comm track.initial.box.diagonalSq] at swapped
    exact swapped
  exact triangle.trans
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct sumLe (by decide +kernel)).trans close)

/-- In `Fin 2`, if `o ≠ z` and `z ≠ u`, then `o = u`. -/
private theorem fin2_eq_of_ne : ∀ {o z u : Fin 2}, o ≠ z → z ≠ u → o = u
  | ⟨0, _⟩, ⟨0, _⟩, _, h0, _ => (h0 rfl).elim
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, _, _ => rfl
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, _, h1 => (h1 rfl).elim
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩, _, h1 => (h1 rfl).elim
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩, _, _ => rfl
  | ⟨1, _⟩, ⟨1, _⟩, _, h0, _ => (h0 rfl).elim
  | ⟨_ + 2, h⟩, _, _, _, _ => False.elim (Nat.not_lt_zero _ (Nat.lt_of_add_lt_add_right h))
  | _, ⟨_ + 2, h⟩, _, _, _ => False.elim (Nat.not_lt_zero _ (Nat.lt_of_add_lt_add_right h))
  | _, _, ⟨_ + 2, h⟩, _, _ => False.elim (Nat.not_lt_zero _ (Nat.lt_of_add_lt_add_right h))

/-- Distinguish two square-root owners whose initial boxes are separated. -/
private theorem distinguish_of_separated {parameter : Canonical} (nonzero : parameter ≠ 0)
    (first second : Owner parameter)
    (separated : first.track.initial.box.Separated second.track.initial.box)
    (equivalent : NamedEquivalent (ownerName first) (ownerName second)) : False := by
  let separation := Box.separationCertificate separated
  let approxEquiv := SquareRootTrackEquivalence.approximationEquivalent_of_rootEquivalent
    nonzero first.track second.track equivalent
  let comparison := approxEquiv.compare 0 0 (separation.gap ^ 2)
    (Arithmetic.pow_pos_direct separation.positive 2)
  have firstInside : first.track.initial.box.Contains
      ((CertifiedSquareRoot.approximation first.track).sample comparison.leftIndex) := by
    have hsample := CertifiedSquareRoot.approximation_sample first.track comparison.leftIndex
    rw [hsample]
    exact (CoherentRoot.state_refines_of_le first.track (Nat.zero_le _)).contains
      (CoherentRoot.state first.track _).box.contains_anchor
  have secondInside : second.track.initial.box.Contains
      ((CertifiedSquareRoot.approximation second.track).sample comparison.rightIndex) := by
    have hsample := CertifiedSquareRoot.approximation_sample second.track comparison.rightIndex
    rw [hsample]
    exact (CoherentRoot.state_refines_of_le second.track (Nat.zero_le _)).contains
      (CoherentRoot.state second.track _).box.contains_anchor
  exact not_lt_of_ge (separation.lower firstInside secondInside)
    (comparison.close (Nat.le_refl _) (Nat.le_refl _))

/-- Distinguish two owners stored in a 2-element vector when their initial boxes are separated. -/
private theorem vector_distinguish {parameter : Canonical} (nonzero : parameter ≠ 0)
    (owners : Purelib.Data.Vector (Owner parameter) 2)
    (separated : (owners 0).track.initial.box.Separated (owners 1).track.initial.box) :
    ∀ (first second : Fin 2),
      NamedEquivalent (ownerName (owners first)) (ownerName (owners second)) →
      first = second
  | ⟨0, _⟩, ⟨0, _⟩, _ => rfl
  | ⟨1, _⟩, ⟨1, _⟩, _ => rfl
  | ⟨0, _⟩, ⟨1, _⟩, equivalent =>
      (distinguish_of_separated nonzero (owners 0) (owners 1) separated equivalent).elim
  | ⟨1, _⟩, ⟨0, _⟩, equivalent =>
      (distinguish_of_separated nonzero (owners 0) (owners 1) separated
        (NamedEquivalent.symm equivalent)).elim
  | ⟨_ + 2, h⟩, _, _ => False.elim (Nat.not_lt_zero _ (Nat.lt_of_add_lt_add_right h))
  | _, ⟨_ + 2, h⟩, _ => False.elim (Nat.not_lt_zero _ (Nat.lt_of_add_lt_add_right h))

/-- Construct a centered square box around `center` with half-width `radius`, if valid. -/
private def makeSquare (center : Canonical) (radius : Rational) : Option Box :=
  if hx : center.re - radius ≤ center.re + radius then
    if hy : center.im - radius ≤ center.im + radius then
      some
        { xLower := center.re - radius
          xUpper := center.re + radius
          yLower := center.im - radius
          yUpper := center.im + radius
          x_valid := hx
          y_valid := hy }
    else none
  else none

/-- Total fallback classification delegating to `OwnerFrame.quadratic` and matching indices. -/
private def fallbackSelect {parameter : Canonical} (nonzero : parameter ≠ 0)
    (owners : Purelib.Data.Vector (Owner parameter) 2)
    (distinguish : ∀ first second,
      NamedEquivalent (ownerName (owners first)) (ownerName (owners second)) → first = second)
    (owner : Owner parameter) :
    NameSelection (fun index => ownerName (owners index)) (ownerName owner) :=
  let quad := OwnerFrame.quadratic nonzero
  let selOwner := quad.select owner
  let sel0 := quad.select (owners 0)
  if h0 : selOwner.index = sel0.index then
    ⟨0, NamedEquivalent.trans selOwner.equivalent
      (NamedEquivalent.trans (by rw [h0]; exact NamedEquivalent.refl _) (NamedEquivalent.symm sel0.equivalent))⟩
  else
    let sel1 := quad.select (owners 1)
    have h1 : selOwner.index = sel1.index := by
      have hne : sel0.index ≠ sel1.index := by
        intro heq
        have eq01 : (0 : Fin 2) = 1 := distinguish 0 1
          (NamedEquivalent.trans sel0.equivalent
            (NamedEquivalent.trans (by rw [heq]; exact NamedEquivalent.refl _)
              (NamedEquivalent.symm sel1.equivalent)))
        exact (by decide : (0 : Fin 2) ≠ 1) eq01
      exact fin2_eq_of_ne h0 hne
    ⟨1, NamedEquivalent.trans selOwner.equivalent
      (NamedEquivalent.trans (by rw [h1]; exact NamedEquivalent.refl _) (NamedEquivalent.symm sel1.equivalent))⟩

/-- Classify a queried square-root owner via `NearReference` against `±reference`, with one Newton refinement
attempt before falling back. -/
private def fastSelect {parameter : Canonical} (nonzero : parameter ≠ 0)
    (owners : Purelib.Data.Vector (Owner parameter) 2)
    (distinguish : ∀ first second,
      NamedEquivalent (ownerName (owners first)) (ownerName (owners second)) → first = second)
    (reference : Canonical) (referenceNorm : Rational)
    (normEq : referenceNorm = Canonical.normSq reference)
    (normPos : 0 < referenceNorm)
    (near0 : SquareRootTrackEquivalence.NearReference
      (CertifiedSquareRoot.approximation (owners 0).track) reference referenceNorm)
    (near1 : SquareRootTrackEquivalence.NearReference
      (CertifiedSquareRoot.approximation (owners 1).track) (-reference) referenceNorm)
    (eps : Rational) (owner : Owner parameter) :
    NameSelection (fun index => ownerName (owners index)) (ownerName owner) :=
  let negNormEq : referenceNorm = Canonical.normSq (-reference) := by
    rw [Canonical.normSq_neg]
    exact normEq
  if h0 : 2 * (Canonical.normSq (owner.track.initial.box.anchor - reference) +
      owner.track.initial.box.diagonalSq) ≤ referenceNorm / 4 then
    ⟨0, SquareRootTrackEquivalence.rootEquivalent_of_approximationEquivalent nonzero
      owner.track (owners 0).track
      (SquareRootTrackEquivalence.approximationEquivalent_of_near_reference
        owner.track (owners 0).track reference referenceNorm normEq normPos
        (nearReference_of_initial owner.track reference referenceNorm h0) near0)⟩
  else if h1 : 2 * (Canonical.normSq (owner.track.initial.box.anchor - (-reference)) +
      owner.track.initial.box.diagonalSq) ≤ referenceNorm / 4 then
    ⟨1, SquareRootTrackEquivalence.rootEquivalent_of_approximationEquivalent nonzero
      owner.track (owners 1).track
      (SquareRootTrackEquivalence.approximationEquivalent_of_near_reference
        owner.track (owners 1).track (-reference) referenceNorm negNormEq normPos
        (nearReference_of_initial owner.track (-reference) referenceNorm h1) near1)⟩
  else
    match tryFastRefine (SquareRootReconditioning.rootPolynomial parameter) owner.ambient owner.track.initial eps with
    | some refined =>
        let common := SquareRootTrackEquivalence.restart (accelerateByAdmission owner.track) refined.val
        have bridge : NamedEquivalent (ownerName owner)
            (CertifiedSquareRoot.root nonzero common).name :=
          SquareRootTrackEquivalence.rootEquivalent_of_initial_strict nonzero owner.track common refined.property.1
        if r0 : 2 * (Canonical.normSq (common.initial.box.anchor - reference) +
            common.initial.box.diagonalSq) ≤ referenceNorm / 4 then
          ⟨0, NamedEquivalent.trans bridge
            (SquareRootTrackEquivalence.rootEquivalent_of_approximationEquivalent nonzero
              common (owners 0).track
              (SquareRootTrackEquivalence.approximationEquivalent_of_near_reference
                common (owners 0).track reference referenceNorm normEq normPos
                (nearReference_of_initial common reference referenceNorm r0) near0))⟩
        else if r1 : 2 * (Canonical.normSq (common.initial.box.anchor - (-reference)) +
            common.initial.box.diagonalSq) ≤ referenceNorm / 4 then
          ⟨1, NamedEquivalent.trans bridge
            (SquareRootTrackEquivalence.rootEquivalent_of_approximationEquivalent nonzero
              common (owners 1).track
              (SquareRootTrackEquivalence.approximationEquivalent_of_near_reference
                common (owners 1).track (-reference) referenceNorm negNormEq normPos
                (nearReference_of_initial common (-reference) referenceNorm r1) near1))⟩
        else fallbackSelect nonzero owners distinguish owner
    | none => fallbackSelect nonzero owners distinguish owner

/-- Assemble a fast `OwnerFrame` from two admitted states around `±reference` if all separation and
near-reference conditions hold. -/
private def tryAssembleFrame {parameter : Canonical} (nonzero : parameter ≠ 0)
    (reference : Canonical) (rad : Rational)
    (st0 st1 : WindingOneState (SquareRootReconditioning.rootPolynomial parameter)
      (largeSquareBox (SquareRootReconditioning.rootPolynomial parameter))) :
    Option (OwnerFrame parameter) :=
  let referenceNorm := Canonical.normSq reference
  if normPos : 0 < referenceNorm then
    if h0 : 2 * (Canonical.normSq (st0.box.anchor - reference) + st0.box.diagonalSq) ≤ referenceNorm / 4 then
      if h1 : 2 * (Canonical.normSq (st1.box.anchor - (-reference)) + st1.box.diagonalSq) ≤ referenceNorm / 4 then
        if hsep : st0.box.Separated st1.box then
          let input := SquareRootReconditioning.isolationInput nonzero
          let elim := quadraticAxisElimination parameter
          let ambient := largeSquareBox (SquareRootReconditioning.rootPolynomial parameter)
          let t0 : WindingOneTrack (SquareRootReconditioning.rootPolynomial parameter) ambient :=
            accelerateByAdmission
              (Purelib.RootIsolation.Track.Newton.Build.ofInitial input.degreeAtLeastTwo input.squarefree elim st0)
          let t1 : WindingOneTrack (SquareRootReconditioning.rootPolynomial parameter) ambient :=
            accelerateByAdmission
              (Purelib.RootIsolation.Track.Newton.Build.ofInitial input.degreeAtLeastTwo input.squarefree elim st1)
          let o0 : Owner parameter := ⟨nonzero, ambient, t0⟩
          let o1 : Owner parameter := ⟨nonzero, ambient, t1⟩
          let owners : Purelib.Data.Vector (Owner parameter) 2 :=
            vectorOfFn fun idx => if idx.val = 0 then o0 else o1
          have hown0 : owners 0 = o0 := by
            change (vectorOfFn fun idx : Fin 2 => if idx.val = 0 then o0 else o1).get 0 = o0
            rw [vectorOfFn_apply]
            rfl
          have hown1 : owners 1 = o1 := by
            change (vectorOfFn fun idx : Fin 2 => if idx.val = 0 then o0 else o1).get 1 = o1
            rw [vectorOfFn_apply]
            rfl
          have hsepVec : (owners 0).track.initial.box.Separated (owners 1).track.initial.box := by
            rw [hown0, hown1]
            exact hsep
          have near0 : SquareRootTrackEquivalence.NearReference
              (CertifiedSquareRoot.approximation (owners 0).track) reference referenceNorm := by
            rw [hown0]
            exact nearReference_of_initial t0 reference referenceNorm h0
          have near1 : SquareRootTrackEquivalence.NearReference
              (CertifiedSquareRoot.approximation (owners 1).track) (-reference) referenceNorm := by
            rw [hown1]
            exact nearReference_of_initial t1 (-reference) referenceNorm h1
          let dist := vector_distinguish nonzero owners hsepVec
          some
            { owners := owners
              distinguish := dist
              select := fastSelect nonzero owners dist reference referenceNorm rfl normPos near0 near1 (rad / 2) }
        else none
      else none
    else none
  else none

/-- Construct a fast admission-certified `OwnerFrame` for `z^2 - parameter`, falling back to `OwnerFrame.quadratic`
if the finite proposal attempt is inconclusive. -/
public def build {parameter : Canonical} (nonzero : parameter ≠ 0) : OwnerFrame parameter :=
  let p := SquareRootReconditioning.rootPolynomial parameter
  let ambient := largeSquareBox p
  let s := approxSqrt parameter
  let sNorm := Canonical.normSq s
  let rad := sqrtRat sNorm / 16
  match makeSquare s rad, makeSquare (-s) rad with
  | some b0, some b1 =>
      match Admission.check p ambient b0 (admissionData p b0) 10,
          Admission.check p ambient b1 (admissionData p b1) 10 with
      | .accepted a0, .accepted a1 =>
          match tryAssembleFrame nonzero s rad a0.state a1.state with
          | some frame => frame
          | none => OwnerFrame.quadratic nonzero
      | _, _ => OwnerFrame.quadratic nonzero
  | _, _ => OwnerFrame.quadratic nonzero

/-- Build a complete `RootFrames` bank for a clear grid using `FastOwnerFrame.build` at every vertex. -/
public def buildRootFrames {polynomial : Purelib.Polynomial.Geometry.ClearPath.GaussianPolynomial}
    {ambient : Box} (grid : Purelib.Polynomial.Geometry.Grid.ClearGrid polynomial ambient) :
    RootFrames grid := by
  let entries : List (RootFrames.RootFrameEntry polynomial) := grid.vertical.flatMap fun vertical =>
    grid.horizontal.map fun horizontal =>
      let pt := Purelib.Data.Gaussian.Components.Basic.point vertical.coordinate horizontal.coordinate
      let seg : Purelib.Polynomial.Geometry.ClearPath.ClearSegment polynomial ambient pt pt :=
        .horizontal vertical.coordinate vertical.coordinate horizontal.coordinate
          vertical.inside.1 vertical.inside.2 vertical.inside.1 vertical.inside.2 horizontal.clearance
      ⟨pt, build seg.start_eval_ne_zero⟩
  refine ⟨entries, ?_⟩
  intro base member
  rcases Purelib.Data.List.Map.mem_map.mp member.1 with ⟨vertical, verticalMember, verticalEq⟩
  rcases Purelib.Data.List.Map.mem_map.mp member.2 with ⟨horizontal, horizontalMember, horizontalEq⟩
  apply Purelib.Data.List.Map.mem_map.mpr
  refine ⟨_, Purelib.Data.List.Flatten.mem_flatMap.mpr
    ⟨vertical, verticalMember, Purelib.Data.List.Map.mem_map.mpr ⟨horizontal, horizontalMember, rfl⟩⟩, ?_⟩
  exact Purelib.Data.Gaussian.Basic.ext verticalEq horizontalEq

end Purelib.Riemann.RootContinuation.FastOwnerFrame
