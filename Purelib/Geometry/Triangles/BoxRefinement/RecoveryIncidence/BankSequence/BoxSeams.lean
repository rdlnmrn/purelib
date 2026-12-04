module

public import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankSequence
import Purelib.Geometry.Triangles.BoxRefinement.RecoverySequence
import Purelib.Data.List.Map

/-! # Protected box seams in ordered bank recovery

The requests retain the original box-line order and a finite budget for every
attempt. Readbacks use the actual terminal bank, including an inconclusive stop.
-/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The original ordered box lines after `count` requests, with explicit fuel. -/
@[expose] def boxSideRequests (box : Box) (count fuel : Nat) : List RecoveryBankRequest :=
  ((boxLines box).drop count).map (fun line => (line, fuel))

/-- The request at an original side is followed by the original later suffix. -/
theorem boxSideRequests_cons (box : Box) (side : Fin 4) (fuel : Nat) :
    boxSideRequests box side.val fuel =
      ((Corners.sideStart box side, Corners.sideFinish box side), fuel) ::
        boxSideRequests box (side.val + 1) fuel := by
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.cases ?_
    (fun i => Fin.cases ?_ (fun empty => Fin.elim0 empty) i) i) i) side
  all_goals exact (rfl)

/-- Every retained side request is clear of the original ascending diagonal. -/
theorem boxSideRequests_diagonal_clear (box : Box) (proper : box.Proper) (fuel : Nat) :
    ∀ request ∈ boxSideRequests box 0 fuel, ¬ StrictEdgeCrossing request.1.1 request.1.2
      (Corners.lowerLeft box) (Corners.upperRight box) := by
  intro request member
  obtain ⟨line, lineMember, same⟩ := Purelib.Data.List.Map.mem_map.mp member
  cases same
  exact boxLines_diagonal_clear box proper line lineMember

/-- All requests after an original side are clear of that oriented side. -/
theorem boxSideRequests_later_clear (box : Box) (proper : box.Proper) (side : Fin 4) (fuel : Nat) :
    ∀ request ∈ boxSideRequests box (side.val + 1) fuel,
      ¬ StrictEdgeCrossing request.1.1 request.1.2
        (Corners.sideStart box side) (Corners.sideFinish box side) := by
  intro request member
  obtain ⟨line, lineMember, same⟩ := Purelib.Data.List.Map.mem_map.mp member
  cases same
  exact box_later_lines_clear box proper side line lineMember

/-- Carry the actual diagonal seam through the ordered side requests.

The seed identifies a bank occurrence before the side runs. The result lies in
their exact final bank, whether the finite sequence finishes or stops early.
-/
def RecoveryBankSequence.boxDiagonalProtected (box : Box) (proper : box.Proper) (fuel : Nat)
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces : List CoordinateTriangle} {previous : Refinement triangle faces} {bank : retained.CurrentBank faces}
    (sequence : RecoveryBankSequence retained (boxSideRequests box 0 fuel) faces previous bank)
    (seed : CyclicIndexedSeam.Protected bank (Corners.lowerLeft box) (Corners.upperRight box)) :
    CyclicIndexedSeam.Protected sequence.bank (Corners.lowerLeft box) (Corners.upperRight box) :=
  sequence.protectedTerminal seed (boxSideRequests_diagonal_clear box proper fuel)

/-- A recovered original side supplies its actual oriented seam on the final bank.

The suffix is exactly the later original box requests. An inconclusive suffix
is retained by the sequence and does not assert recovery of any later side.
-/
@[expose] def RecoveryBankSequence.recoveredBoxSideProtected (box : Box) (proper : box.Proper)
    (side : Fin 4) (fuel : Nat)
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces : List CoordinateTriangle} {previous : Refinement triangle faces} {bank : retained.CurrentBank faces}
    (run : RecoveryBankIteration retained (Corners.sideStart box side) (Corners.sideFinish box side)
      fuel faces previous bank)
    (recovered : run.IsRecovered)
    (tail : RecoveryBankSequence retained (boxSideRequests box (side.val + 1) fuel)
      run.terminal.faces run.terminal.refinement run.terminal.bank) :
    CyclicIndexedSeam.Protected tail.bank (Corners.sideStart box side) (Corners.sideFinish box side) ⊕
      CyclicIndexedSeam.Protected tail.bank (Corners.sideFinish box side) (Corners.sideStart box side) :=
  RecoveryBankSequence.recoveredHeadProtected run recovered tail
    (boxSideRequests_later_clear box proper side fuel)

/-- The diagonal request followed by the four original box-side requests. -/
@[expose] def boxSeamRequests (box : Box) (diagonalFuel sideFuel : Nat) : List RecoveryBankRequest :=
  ((Corners.lowerLeft box, Corners.upperRight box), diagonalFuel) :: boxSideRequests box 0 sideFuel

/-- The original ordered side requests are pairwise noncrossing in their execution order. -/
theorem boxSideRequests_pairwise (box : Box) (proper : box.Proper) (fuel : Nat) :
    (boxSideRequests box 0 fuel).Pairwise
      (fun earlier later => ¬ StrictEdgeCrossing later.1.1 later.1.2 earlier.1.1 earlier.1.2) := by
  change List.Pairwise (fun earlier later : RecoveryBankRequest =>
      ¬ StrictEdgeCrossing later.1.1 later.1.2 earlier.1.1 earlier.1.2)
    [((Corners.sideStart box 0, Corners.sideFinish box 0), fuel),
     ((Corners.sideStart box 1, Corners.sideFinish box 1), fuel),
     ((Corners.sideStart box 2, Corners.sideFinish box 2), fuel),
     ((Corners.sideStart box 3, Corners.sideFinish box 3), fuel)]
  apply List.Pairwise.cons (boxSideRequests_later_clear box proper 0 fuel)
  apply List.Pairwise.cons (boxSideRequests_later_clear box proper 1 fuel)
  apply List.Pairwise.cons (boxSideRequests_later_clear box proper 2 fuel)
  apply List.Pairwise.cons (boxSideRequests_later_clear box proper 3 fuel)
  exact List.Pairwise.nil

/-- Each later request is noncrossing with every preceding request in the box assembly. -/
theorem boxSeamRequests_pairwise (box : Box) (proper : box.Proper) (diagonalFuel sideFuel : Nat) :
    (boxSeamRequests box diagonalFuel sideFuel).Pairwise
      (fun earlier later => ¬ StrictEdgeCrossing later.1.1 later.1.2 earlier.1.1 earlier.1.2) :=
  List.Pairwise.cons (boxSideRequests_diagonal_clear box proper sideFuel)
    (boxSideRequests_pairwise box proper sideFuel)

/-- Indexed seams for the recovered prefix of an actual ordered bank sequence.

There is one entry per recovered run, in request order, on the sequence's final
bank. An inconclusive stop contributes no entry and retains its unvisited suffix
in the sequence itself. Each sum records the actual first-slot orientation.
-/
@[expose] def RecoveryBankSequence.RecoveredSeams
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork} :
    {requests : List RecoveryBankRequest} → {faces : List CoordinateTriangle} →
    {previous : Refinement triangle faces} → {bank : retained.CurrentBank faces} →
    RecoveryBankSequence retained requests faces previous bank → Type
  | _, _, _, _, .nil => PUnit
  | _, _, _, _, .stopped .. => PUnit
  | _, _, _, _, .cons (first := first) (last := last) _ _ tail =>
    (CyclicIndexedSeam.Protected tail.bank first last ⊕
      CyclicIndexedSeam.Protected tail.bank last first) × tail.RecoveredSeams

/-- Produce every recovered seam by transporting its actual inserted slots.

Pairwise clearance concerns the original ordered requests. The operation uses
only genuinely recovered heads and the exact intervening banks, including a
final inconclusive attempt.
-/
def RecoveryBankSequence.recoveredSeams
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork} :
    {requests : List RecoveryBankRequest} → {faces : List CoordinateTriangle} →
    {previous : Refinement triangle faces} → {bank : retained.CurrentBank faces} →
    (sequence : RecoveryBankSequence retained requests faces previous bank) →
    requests.Pairwise (fun earlier later =>
      ¬ StrictEdgeCrossing later.1.1 later.1.2 earlier.1.1 earlier.1.2) → sequence.RecoveredSeams
  | _, _, _, _, .nil, _ => PUnit.unit
  | _, _, _, _, .stopped .., _ => PUnit.unit
  | _, _, _, _, .cons run recovered tail, clear =>
    ⟨recoveredHeadProtected run recovered tail (List.pairwise_cons.mp clear).1,
      tail.recoveredSeams (List.pairwise_cons.mp clear).2⟩

/-- Read the actual recovered diagonal and side seams on one final bank.

The input is the ordered five-request sequence itself. Every returned side slot
comes from its own recovered run; `sequence.stops` and `sequence.remaining`
continue to report the actual attempted prefix and unvisited suffix. These
slots do not establish nonzero adjacent face area or oriented half-face coverage.
-/
def RecoveryBankSequence.boxSeams (box : Box) (proper : box.Proper) (diagonalFuel sideFuel : Nat)
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces : List CoordinateTriangle} {previous : Refinement triangle faces} {bank : retained.CurrentBank faces}
    (sequence : RecoveryBankSequence retained (boxSeamRequests box diagonalFuel sideFuel) faces previous bank) :
    sequence.RecoveredSeams :=
  sequence.recoveredSeams (boxSeamRequests_pairwise box proper diagonalFuel sideFuel)

end Purelib.Geometry.Triangles.BoxRefinement
