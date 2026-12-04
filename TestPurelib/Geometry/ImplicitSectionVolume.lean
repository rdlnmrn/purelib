module

import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition
meta import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition
import Purelib.Geometry.Space.Tetrahedron.CommonFace.Proposal
meta import Purelib.Geometry.Space.Tetrahedron.CommonFace.Proposal
import Purelib.Geometry.Surfaces.Implicit.Mesh.Preparation
meta import Purelib.Geometry.Surfaces.Implicit.Mesh.Preparation
import Purelib.Geometry.Space.Tetrahedron.CommonFace.Proposal.Automatic
meta import Purelib.Geometry.Space.Tetrahedron.CommonFace.Proposal.Automatic
import Purelib.Polynomial.Multivariate.Evaluation
meta import Purelib.Polynomial.Multivariate.Sparse
meta import Purelib.Data.Rat.Fraction
meta import Purelib.Data.Rat.Fraction.Field

/-! # Executable recovery of a linear section from an original rational zero -/

namespace TestPurelib.Geometry.ImplicitSectionVolume

open Purelib.Data.Fin (Bijection)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data.Rat.Interval.Bisection (Bracket)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.Geometry.Space.Tetrahedron (CommonFace)
open Purelib.Geometry.Surfaces.Implicit
open Purelib.Polynomial.Multivariate (Sparse)

/-- The original closed unit cube for the section inspection. -/
private def cube : Box :=
  let axis : Bounds := ⟨0, 1, by decide +kernel⟩
  ⟨fun _ => axis⟩

/-- All original axes have positive width. -/
private theorem proper : cube.Proper := by
  intro axis
  exact (by decide +kernel : (0 : Rational) < 1)

/-- The original linear equation has its sheet half way between the two coordinate endpoints. -/
private def plane : Sparse Rational 3 := (Sparse.atom 0).sub (Sparse.constant (1 / 2))

/-- A point on the original sheet, above the cut in the second coordinate. -/
private def point : Fin 3 → Rational := fun axis => if axis = 0 then 1 / 2 else 1

/-- The original point belongs to the given box. -/
private theorem inside : cube.Contains point := by
  intro axis
  have choices : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2 := by decide
  rcases choices axis with same | same | same <;> cases same <;> decide +kernel

/-- The symbolic equation has exact zero at the original point. -/
private theorem point_zero : plane.eval point = 0 := by
  unfold plane
  rewrite [Sparse.eval_sub, Sparse.eval_atom, Sparse.eval_constant]
  decide +kernel

/-- The used leaf index and linear point are recovered by the actual bounded procedure. -/
private def locatesAcceptedSection : Bool :=
  let partition := Box.Partition.bisect [1] cube
  let volume := SectionVolume.inspect plane partition
  match volume.verify with
  | .valid ready =>
    let located := (volume.locateZero ready proper point inside point_zero).toFiberLocation
    decide (located.leaf.val = 1) && decide (located.linearPoint.val.affine located.readings.value = 0)
  | .invalid _ _ => false

/-- Locate a nonzero-residual point beside the original sheet and check its retained clock enclosure. -/
private def locatesNearSection : Bool :=
  let cut : Box.Cut cube := ⟨0, 1 / 4, by decide +kernel, by decide +kernel⟩
  let partition := Box.Partition.split cut (.leaf cut.below) (.leaf cut.above)
  let volume := SectionVolume.inspect plane partition
  let observation : Fin 3 → Rational := fun axis => if axis = 0 then 9 / 16 else 1
  have inBox : cube.Contains observation := by
    intro axis
    by_cases first : axis = 0
    · rw [first]
      decide +kernel
    · change 0 ≤ (if axis = 0 then 9 / 16 else 1 : Rational) ∧
        (if axis = 0 then 9 / 16 else 1 : Rational) ≤ 1
      rw [ite_eq_right first]
      decide +kernel
  match volume.verify with
  | .invalid _ _ => false
  | .valid ready =>
    let clearance := volume.clearance ready
    if small : Fraction.abs (plane.eval observation) < clearance.margin then
      let location := volume.locateNear ready proper clearance observation inBox small
      let initial := location.admitted.faceSigns.crossing location.tetrahedron.barycentric location.mixed
      let bracket := (Bracket.latest (initial.refine 4)).interval
      let time := location.tetrahedron.barycentric.mass location.readings.label true
      let payment := (1 / 16) / location.attempt.slope.lower
      let sample := location.lowerSample 4
      decide (plane.eval observation = 1 / 16 ∧ clearance.margin = 1 / 4 ∧ location.leaf.val = 1 ∧
        location.linearPoint.val.affine location.readings.value = 0 ∧
        bracket.lower - payment ≤ time ∧ time ≤ bracket.upper + payment ∧ sample 0 = 31 / 64 ∧
        Fraction.abs (observation 0 - sample 0) ≤ 7 / 64)
    else false

/-- A zero at a grid vertex retains that exact index and value. -/
private def reportsOriginalVertex : Bool :=
  match TetrahedronInspection.inspect (Sparse.atom 0) cube 0 with
  | .gridZero readings vertex _ => decide (vertex = 0) && decide (readings.value vertex = 0)
  | _ => false

/-- All original tetrahedra resolve although some enclosing-box tests remain inconclusive. -/
private def usesFaceInterpolation : Bool :=
  let x : Sparse Rational 3 := Sparse.atom 0
  let y : Sparse Rational 3 := Sparse.atom 1
  let z : Sparse Rational 3 := Sparse.atom 2
  let base := (x.sub y).add (Sparse.constant (1 / 2))
  let equation := base.add ((Sparse.constant (1 / 100)).mul (z.mul z))
  let observed := TetrahedronInspection.inspect equation cube 5
  match TetrahedronInspection.inspect equation cube 1, observed with
  | .mixed _ crossing, .oneSide _ true _ _ attempt =>
    attempt.interpolation.isSome && crossing.lastRange.interpolation.isSome && crossing.correlatedSlope.isSome &&
      decide (attempt.coarse.range.Contains 0 ∧ attempt.range.lower = 12 / 25 ∧ attempt.range.upper = 38 / 25 ∧
        crossing.lastRange.coarse.range.Contains 0 ∧ crossing.coarseSlope.lower ≤ 0 ∧
        crossing.slope.lower = 49 / 50 ∧ crossing.slope.upper = 51 / 50) &&
      decide (∀ tetrahedron : Fin 6, (TetrahedronInspection.inspect equation cube tetrahedron).Resolved)
  | _, _ => false

/-- A separating plane identifies the three actual common vertices of the first two cube tetrahedra. -/
private def checksCommonFace : Bool :=
  let first := cube.tetrahedronVertices 0
  let last := cube.tetrahedronVertices 1
  let diagonal : Plane3 Rational := ⟨⟨0, 1, -1⟩, 0⟩
  let proposal : CommonFace.Proposal first last :=
    ⟨Bijection.identity 4, fun index => decide (index ≠ 1), 1, fun _ => diagonal⟩
  let bad : CommonFace.Proposal first last := { proposal with shared := fun _ => true }
  match CommonFace.Proposal.verify (proposal := proposal) proposal.inspect,
      CommonFace.Proposal.verify (proposal := bad) bad.inspect with
  | .certified face _ _, .unresolvedVertex _ unmatched _ =>
    face.shared 0 && !face.shared 1 && face.shared 2 && face.shared 3 && decide (unmatched = 1)
  | _, _ => false

/-- The actual normalized proposal checks the shared triangle between unequal-width original leaves. -/
private def checksUnequalContact : Bool :=
  let cut : Box.Cut cube := ⟨0, 1 / 4, by decide +kernel, by decide +kernel⟩
  match Box.Partition.Tetrahedra.contactProposal? cut.below cut.above 3 0 with
  | none => false
  | some proposal =>
    match CommonFace.Proposal.verify proposal.inspect with
    | .certified face _ _ =>
      !face.shared 0 && face.shared 1 && face.shared 2 && face.shared 3 &&
        decide (face.order.forward 1 = 0 ∧ face.order.forward 2 = 1 ∧ face.order.forward 3 = 2)
    | _ => false

/-- The generated proposal accepts an empty closed level and retains a crossing's boundary obstruction. -/
private def preparesOriginalBox : Bool :=
  let input := SectionInput.atDepth cube 0
  match input.prepare (Sparse.constant 1), input.prepare plane with
  | .prepared empty, .boundary _ axis upper leafIndex _ =>
    match empty.triangulate, empty.observeFace point with
    | .ready mesh, .unresolved value _ _ =>
      decide (empty.flat.faceCount = 0 ∧ mesh.euler = 0 ∧ empty.clearance.margin = 1 ∧ value = 1 ∧
        axis = 1 ∧ upper = false ∧ leafIndex.val = 0)
    | _, _ => false
  | _, _ => false

/-- The original quartic is strictly positive even though an unsubdivided range straddles zero. -/
private def positiveQuartic : Sparse Rational 3 :=
  let x : Sparse Rational 3 := Sparse.atom 0
  let square := x.mul x
  ((square.mul square).sub square).add (Sparse.constant (3 / 5))

/-- The refined section proposal succeeds and retains the lower-capacity failure on the same input. -/
private def preparesQuartic : Bool :=
  let boundary := BoundaryPartition.bisect cube [0, 0, 0]
  let input := SectionInput.ofPartition (.leaf cube) boundary
  match input.prepare positiveQuartic, input.prepareWithSimplex positiveQuartic 64,
      input.prepareWithSimplex positiveQuartic 4096 with
  | .unresolvedSection _ _ _, .unresolvedSimplex limited _ leaf _, .prepared ready =>
    match limited.simplex, ready.inspection.simplex, ready.triangulate with
    | some low, some high, .ready mesh =>
      let attempts := (low.2.attempts.get leaf)
      let saves := (high.2.attempts.get leaf)
      let indices := List.ofFn fun index : Fin 6 => index
      let checked := indices.all fun index =>
        match attempts.get index, saves.get index with
        | .prepared _ (.limited stopped), .prepared _ (.expanded _ (.accepted saved)) =>
          decide (64 < stopped.count ∧ saved.candidate.rows.length = 35)
        | _, _ => false
      checked && decide (low.1 = 64 ∧ high.1 = 4096 ∧ ready.flat.faceCount = 0 ∧ mesh.euler = 0)
    | _, _, _ => false
  | _, _, _ => false

/-- A submitted bad plane retains its exact original attempt and failure through mesh preparation. -/
private def rejectsSubmittedPair : Bool :=
  let original := SectionInput.atDepth cube 0
  let automatic := Purelib.Geometry.Space.Box.Partition.Tetrahedra.automaticProposals original.partition
  let wrong : Plane3 Rational := ⟨⟨0, 0, 0⟩, 0⟩
  let input := { original with intersections := .submitted (fun first last =>
    if first.val = 1 ∧ last.val = 3 then CommonFace.Proposal.separatedBy wrong else automatic first last) }
  match input.prepare (Sparse.constant 1) with
  | .pair inscription pair _ =>
    match (inscription.get pair).outcome with
    | .unresolvedVertex _ vertex _ => decide (pair.val = 9 ∧ vertex = 0)
    | _ => false
  | _ => false

#guard rejectsSubmittedPair

#guard locatesAcceptedSection
#guard locatesNearSection
#guard reportsOriginalVertex
#guard usesFaceInterpolation
#guard checksCommonFace
#guard checksUnequalContact
#guard preparesOriginalBox
#guard preparesQuartic

end TestPurelib.Geometry.ImplicitSectionVolume
