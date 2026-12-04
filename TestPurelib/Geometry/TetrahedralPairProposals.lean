module

import Purelib.Geometry.Space.Box.Partition.Tetrahedra.Automatic
import Purelib.Geometry.Space.Tetrahedron.CommonFace.Proposal.Automatic
meta import Purelib.Geometry.Space.Box.Partition.Tetrahedra.Automatic
meta import Purelib.Geometry.Space.Tetrahedron.CommonFace.Proposal.Automatic
meta import Purelib.Data.Rat.Fraction
meta import Purelib.Data.Rat.Fraction.Field

/-! # Exact automatic pair proposals with slanted and Cartesian separators -/

namespace TestPurelib.Geometry.TetrahedralPairProposals

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space
open Purelib.Geometry.Space.Metric (Plane3)
open Box.Partition
open Tetrahedron (CommonFace Separation)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- Read the four original declared coordinates in their original order. -/
private def tetrahedron (a b c d : Vector3 Rational) : Fin 4 → Vector3 Rational :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d Fin.elim0)))

/-- The first tetrahedron spans the plane through the triangle with coordinate sum two from below. -/
private def below : Fin 4 → Vector3 Rational :=
  tetrahedron ⟨0, 0, 0⟩ ⟨1, 1, 0⟩ ⟨1, 0, 1⟩ ⟨0, 1, 1⟩

/-- The opposite tetrahedron retains the same triangle in another original vertex order. -/
private def above : Fin 4 → Vector3 Rational :=
  tetrahedron ⟨1, 0, 1⟩ ⟨1, 1, 1⟩ ⟨0, 1, 1⟩ ⟨1, 1, 0⟩

/-- The slanted support plane recovers the three actual matching vertices. -/
private def slantedFace : Bool :=
  let proposal := CommonFace.Proposal.automatic below above
  let attempt := proposal.inspect
  match CommonFace.Proposal.verify attempt with
  | .certified face _ _ =>
    decide (face.shared 0 = false ∧ face.shared 1 = true ∧ face.shared 2 = true ∧ face.shared 3 = true ∧
      face.order.forward 1 = 3 ∧ face.order.forward 2 = 0 ∧ face.order.forward 3 = 2)
  | _ => false

#guard slantedFace

/-- The first cell of a separated pair whose strict separator uses crossed edges. -/
private def crossedFirst : Fin 4 → Vector3 Rational :=
  tetrahedron ⟨-2, -2, -1⟩ ⟨-2, 2, -2⟩ ⟨-1, 3, -2⟩ ⟨2, -3, 2⟩

/-- The second cell of the same separated pair. -/
private def crossedLast : Fin 4 → Vector3 Rational :=
  tetrahedron ⟨3, 1, 1⟩ ⟨-1, 2, 3⟩ ⟨2, 2, -1⟩ ⟨-3, -1, 1⟩

/-- A strict crossed-edge plane is checked, and the original pair is certified with no common vertices. -/
private def crossedEdges : Bool :=
  let candidates := Separation.inspectCandidates crossedFirst crossedLast
  let proposal := CommonFace.Proposal.ofCandidates candidates
  let separates := (Separation.acceptedPlanes candidates).any fun plane => decide (plane.normal = ⟨0, 26, 39⟩)
  match CommonFace.Proposal.verify proposal.inspect with
  | .certified face _ _ => separates && (List.ofFn face.shared).all (! ·)
  | _ => false

#guard crossedEdges

/-- A translation into the first simplex leaves an actual unresolved original vertex. -/
private def overlap : Bool :=
  let first := tetrahedron ⟨0, 0, 0⟩ ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ ⟨0, 0, 1⟩
  let last := tetrahedron ⟨1 / 4, 0, 0⟩ ⟨5 / 4, 0, 0⟩ ⟨1 / 4, 1, 0⟩ ⟨1 / 4, 0, 1⟩
  let candidates := Separation.inspectCandidates first last
  let proposal := CommonFace.Proposal.ofCandidates candidates
  match CommonFace.Proposal.verify proposal.inspect with
  | .unresolvedVertex _ index _ => candidates.any (fun tried => !decide tried.2.Accepted) && decide (index = 0)
  | _ => false

#guard overlap

/-- All ordered pairs of the twelve tetrahedra in two adjacent equal leaves verify. -/
private def splitCube : Bool :=
  let unit : Box := ⟨fun _ => ⟨0, 1, by decide⟩⟩
  let partition := Box.Partition.bisect [0] unit
  let inspection := Tetrahedra.inspect partition (Tetrahedra.automaticProposals partition)
  match Tetrahedra.verify inspection with
  | .valid _ => true
  | .invalid _ _ => false

#guard splitCube

/-- A retained pair table reports the first unresolved proposal at its original flattened position. -/
private def reportsFirstPair : Bool :=
  let unit : Box := ⟨fun _ => ⟨0, 1, by decide⟩⟩
  let partition : unit.Partition := .leaf unit
  let original := Tetrahedra.automaticProposals partition
  let wrong : Plane3 Rational := ⟨⟨0, 0, 0⟩, 0⟩
  let proposals : Tetrahedra.Proposals partition := fun first last =>
    if (first.val = 1 ∧ last.val = 3) ∨ (first.val = 4 ∧ last.val = 0) then
      CommonFace.Proposal.separatedBy wrong
    else original first last
  let inspected := Tetrahedra.inspect partition proposals
  match Tetrahedra.verify inspected with
  | .valid _ => false
  | .invalid pair _ =>
    match (inspected.get pair).outcome with
    | .unresolvedVertex _ vertex _ => decide (pair.val = 9 ∧ vertex = 0)
    | _ => false

#guard reportsFirstPair

/-- The compact automatic bank keeps touching tetrahedra inspected and reads both strict orientations. -/
private def compactCube : Bool :=
  let unit : Box := ⟨fun _ => ⟨0, 1, by decide⟩⟩
  let partition := Box.Partition.bisect [0, 0] unit
  if enough : 3 < partition.leaves.length then
    let first : Fin partition.leaves.length := ⟨0, (by decide : 0 < 3).trans enough⟩
    let next : Fin partition.leaves.length := ⟨1, (by decide : 1 < 3).trans enough⟩
    let last : Fin partition.leaves.length := ⟨3, enough⟩
    let bank := Tetrahedra.inspectAutomatic partition
    match (bank.get first).get last, (bank.get last).get first, (bank.get first).get next, bank.verify with
    | .separated (.before _ _), .separated (.after _ _), .inspected rows, .certified ready =>
      let forward := bank.checkedFace ready (Fin.mkDivMod first 2) (Fin.mkDivMod last 4)
      let backward := bank.checkedFace ready (Fin.mkDivMod last 4) (Fin.mkDivMod first 2)
      !(forward.shared 0) && !(backward.shared 3) && decide (rows.get 0).outcome.Accepted
    | _, _, _, _ => false
  else false

#guard compactCube

end TestPurelib.Geometry.TetrahedralPairProposals
