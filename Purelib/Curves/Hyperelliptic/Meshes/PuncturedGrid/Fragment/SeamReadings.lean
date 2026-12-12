module
import Purelib.Curves.Hyperelliptic.Integration.RectangularSharedPrimitives

import Purelib.Polynomial.Dense.Gaussian.Basic
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.List.Membership
import Purelib.Data.List.Append
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Norm.Sum.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.CommonMeshes
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.BankReadings
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.LiftedReadings
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.RootedWords
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedPrimitiveSplits
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Roots.SquareRoot.Grid.RootEdgeBank
import Purelib.Roots.SquareRoot.Grid.RootFrames
import Init.Data.List.Basic
import Init.Data.List.Lemmas
import Init.Prelude
import Mathlib.Data.Nat.Basic
import Mathlib.Order.Defs.PartialOrder
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.RegularFaces
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.SharedComparison
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.SheetEntries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Geometry.Rectangle.Partition.RectangularCommonMesh
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Polynomial.Geometry.Grid.EdgeSides
import Purelib.Integration.Rectangular.RectangularSheetGauge
import Purelib.Integration.Rectangular.RectangularRefinementSigns
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedEdgeFaces
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedFaceLookup
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.RectangularFaceModels
import Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Roots.OwnerTraceReadings
import Purelib.Curves.Hyperelliptic.Readings.RectangularExteriorBoundary
import Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests
import Purelib.Roots.Continuation.RootOwnerFrames
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Tactic.Ring

open Purelib.Data.Gaussian.Norm.Sum

public section

/-!
# Exact cancellation of intermediate original fragment readings

The cached closed original word is reduced to changes of face chart.
Equal-chart endpoint readings cancel literally. Every retained transition
keeps the original common point and query-root agreement; no transition
between different charts is declared small or discarded.
-/

section

open Purelib
open Purelib.Approximation
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.CommonMeshes
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.LiftedReadings.BranchCellBank
open
  LiftedReadings.ClearGrid.RegularPrimitiveFragment.SheetEntry
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.RootedWords
open Purelib.Curves.Hyperelliptic.Readings.RectangularPrimitiveBoundary

open Purelib.Data.List

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Hyperelliptic.Meshes (FramedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedPrimitiveSplits (PrimitiveAxes)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh (LiftedMesh)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.CommonMeshes (FaceMeshBudgets FaceSharedMeshes)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData (FacePrimitiveBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.RootedWords (LiftedFragment)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.RootedWords.LiftedFragment (RootedWord)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open _root_.Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)

open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

variable {numerator : CoefficientPolynomial}

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Curves.Hyperelliptic.Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : FramedPuncturedGrid curve branches higher}
  {frames : Roots.SquareRoot.Grid.RootFrames base.bank.grid} {vertices :
    Roots.SquareRoot.Grid.LiftedVertices.VertexBank base.bank.grid} {edges :
    Roots.SquareRoot.Grid.RootEdgeBank frames}
  {source : Differential genus} {axes :
    PrimitiveAxes base.bank.grid}
  {domains : FaceDomainBank frames
    base.faces.regulars} {mesh : LiftedMesh vertices edges base.faces}
  {count : Nat} {target : Rational}
  {points : List Data.Gaussian.Basic.Canonical} {tolerance : Rational} {index : Nat}
  {budgets : FaceMeshBudgets source points tolerance (numerator := numerator)
    domains} {numerics : FacePrimitiveBank source
    index (numerator := numerator) domains}

open Purelib.Curves.Hyperelliptic.Integration.RectangularSharedPrimitives renaming SharedPrimitiveValues -> SharedValues

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.SeamReadings

/-- A chart is an actual retained face-bank position and its root sheet. -/
@[expose] def chart (piece : LiftedFragment axes domains mesh source count target) : Fin
  base.faces.regulars.length × Fin 2 :=
  ⟨piece.fragment.face.located.index, piece.assigned.entry.sheet⟩

/-- Read the supplied point from the actual fragment's retained face-bank position and root sheet. -/
@[expose] def atPoint (piece : LiftedFragment axes domains mesh source count target) (shared :
  FaceSharedMeshes budgets numerics)
    (point : Data.Gaussian.Basic.Canonical) : Gaussian :=
  SharedValues.atPoint
    ((FaceSharedMeshes.get shared (chart
      piece).1).atSheet (chart piece).2).readings point

/-- The assigned fragment mesh reading equals the reading selected by its exact original chart identity. -/
theorem assigned_atPoint (piece : LiftedFragment axes domains mesh source count target)
    (shared : FaceSharedMeshes budgets numerics) (point : Data.Gaussian.Basic.Canonical) :
    SharedValues.atPoint
      (BankReadings.meshReadings piece.assigned shared).readings point =
      atPoint piece shared point :=
  (DomainMeshReadings.castDomain_atPoint piece.assigned.domain_eq.symm
    (((FaceSharedMeshes.get shared piece.fragment.face.located.index).castFace
      piece.fragment.face.located.indexed).atSheet
      piece.assigned.entry.sheet) point).trans
    (FaceMeshReadings.castFace_atPoint piece.fragment.face.located.indexed
      (FaceSharedMeshes.get shared piece.fragment.face.located.index) piece.assigned.entry.sheet point)

/-- The actual fragment value equals the difference of its retained chart's original endpoint readings. -/
theorem value_eq_atPoint (piece : LiftedFragment axes domains mesh source count target)
    (shared : FaceSharedMeshes budgets numerics) :
    piece.value shared = (atPoint piece) shared
      piece.last - (atPoint piece) shared piece.first :=
  (LiftedSource.value_eq piece.occurrence shared).trans
    (congrArg₂ (· - ·) (assigned_atPoint piece shared
      piece.last) (assigned_atPoint piece shared
      piece.first))

/-- Equal retained face-and-sheet charts give equal readings at equal original points. -/
theorem atPoint_eq_of_chart {first last : LiftedFragment axes domains mesh source count target}
    (shared : FaceSharedMeshes budgets numerics) (equal :
      (chart first) =
      (chart last))
    {a b : Data.Gaussian.Basic.Canonical} (pointEq : a = b) :
      (atPoint first) shared a =
      (atPoint last) shared b :=
  congrArg₂ (fun (owner : Fin base.faces.regulars.length × Fin 2) point =>
    SharedValues.atPoint
      ((FaceSharedMeshes.get shared owner.1).atSheet owner.2).readings point) equal pointEq

/-- Endpoint-matching, distinct-chart, and reading-readback laws for a chart-changing seam. -/
structure SeamLaws (shared : FaceSharedMeshes budgets numerics)
    (left right : LiftedFragment axes domains mesh source count target)
    (leftValue rightValue value : Data.Gaussian.Basic.Canonical) : Prop where
  /-- The actual original transition endpoints are the same coordinate. -/
  coordinate : left.last = right.first
  /-- The actual original endpoint root names retain a comparison witness. -/
  roots : Nonempty (NamedEquivalent left.lastName right.firstName)
  /-- The two retained face-bank and root-sheet chart identities are distinct. -/
  different : chart left ≠ chart right
  /-- The left cache equals the retained left fragment's actual terminal reading. -/
  leftValue_eq : leftValue = atPoint left shared left.last
  /-- The right cache equals the retained right fragment's actual initial reading. -/
  rightValue_eq : rightValue = atPoint right shared right.first
  /-- The transition discrepancy is exactly the difference of its retained endpoint reading caches. -/
  value_eq : value = leftValue - rightValue

/-- A genuine change of chart, carrying both actual original endpoint roots and cached numerical readings. The root
comparison is erased proof data. -/
structure Seam (shared : FaceSharedMeshes budgets numerics) : Type 2 where
  /-- The original fragment ending at this retained chart transition. -/
  left : LiftedFragment axes domains mesh source count target
  /-- The original fragment beginning at this retained chart transition. -/
  right : LiftedFragment axes domains mesh source count target
  /-- The cached original left-chart endpoint reading. -/
  leftValue : Data.Gaussian.Basic.Canonical
  /-- The cached original right-chart endpoint reading. -/
  rightValue : Data.Gaussian.Basic.Canonical
  /-- The cached actual left-minus-right chart-transition discrepancy. -/
  value : Data.Gaussian.Basic.Canonical
  /-- Endpoint-matching, distinct-chart, and reading-readback laws. -/
  laws : SeamLaws (axes := axes) (mesh := mesh) (count := count) (target := target)
    shared left right leftValue rightValue value

constructive_injectivity Seam

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.SeamReadings

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.SeamReadings.Seam

/-- The actual original transition endpoints are the same coordinate. -/
theorem coordinate {shared : FaceSharedMeshes budgets numerics}
    (seam : Seam (axes := axes) (mesh := mesh) (count := count) (target := target) shared) :
    seam.left.last = seam.right.first :=
  seam.laws.coordinate

/-- The actual original endpoint root names retain a comparison witness. -/
theorem roots {shared : FaceSharedMeshes budgets numerics}
    (seam : Seam (axes := axes) (mesh := mesh) (count := count) (target := target) shared) :
    Nonempty (NamedEquivalent seam.left.lastName seam.right.firstName) :=
  seam.laws.roots

/-- The two retained face-bank and root-sheet chart identities are distinct. -/
theorem different {shared : FaceSharedMeshes budgets numerics}
    (seam : Seam (axes := axes) (mesh := mesh) (count := count) (target := target) shared) :
    SeamReadings.chart seam.left ≠ SeamReadings.chart seam.right :=
  seam.laws.different

/-- The left cache equals the retained left fragment's actual terminal reading. -/
theorem leftValue_eq {shared : FaceSharedMeshes budgets numerics}
    (seam : Seam (axes := axes) (mesh := mesh) (count := count) (target := target) shared) :
    seam.leftValue = SeamReadings.atPoint seam.left shared seam.left.last :=
  seam.laws.leftValue_eq

/-- The right cache equals the retained right fragment's actual initial reading. -/
theorem rightValue_eq {shared : FaceSharedMeshes budgets numerics}
    (seam : Seam (axes := axes) (mesh := mesh) (count := count) (target := target) shared) :
    seam.rightValue = SeamReadings.atPoint seam.right shared seam.right.first :=
  seam.laws.rightValue_eq

/-- The transition discrepancy is exactly the difference of its retained endpoint reading caches. -/
theorem value_eq {shared : FaceSharedMeshes budgets numerics}
    (seam : Seam (axes := axes) (mesh := mesh) (count := count) (target := target) shared) :
    seam.value = seam.leftValue - seam.rightValue :=
  seam.laws.value_eq

/-- Cache the original endpoint readings and discrepancy at the supplied genuine chart transition, retaining coordinate
and root agreement. -/
@[expose] def build (shared : FaceSharedMeshes budgets numerics)
    (left right : LiftedFragment axes domains mesh source count target)
    (coordinate : left.last = right.first) (roots : Nonempty (NamedEquivalent left.lastName
      right.firstName))
    (different : (SeamReadings.chart left) ≠
      (SeamReadings.chart right)) :
      Seam (axes := axes) (mesh := mesh) (count :=
      count) (target := target) shared :=
  let first := (SeamReadings.atPoint left) shared left.last
  let last := (SeamReadings.atPoint right) shared right.first
  { left := left
    right := right
    leftValue := first
    rightValue := last
    value := first - last
    laws := by
      exact
        { coordinate := coordinate
          roots := roots
          different := different
          leftValue_eq := rfl
          rightValue_eq := rfl
          value_eq := rfl } }

/-- Retain an actual chart-changing junction before the original tail, cancelling equal-chart endpoint readings exactly.
-/
@[expose] def prepend (shared : FaceSharedMeshes budgets numerics)
    (left right : LiftedFragment axes domains mesh source count target)
    (coordinate : left.last = right.first) (roots : Nonempty (NamedEquivalent left.lastName
      right.firstName))
    (tail : List (Seam (axes := axes) (mesh := mesh)
      (count := count) (target := target) shared)) : List
      (Seam (axes := axes) (mesh := mesh) (count :=
      count) (target := target) shared) :=
  if equal : (SeamReadings.chart left) =
    (SeamReadings.chart right) then tail else
    build shared left right coordinate roots equal
    :: tail

/-- Every retained prepended seam is the supplied original junction or an unchanged member of the tail. -/
theorem prepend_member (shared : FaceSharedMeshes budgets numerics)
    (left right : LiftedFragment axes domains mesh source count target)
    (coordinate : left.last = right.first) (roots : Nonempty (NamedEquivalent left.lastName
      right.firstName))
    (tail : List (Seam (axes := axes) (mesh := mesh)
      (count := count) (target := target) shared))
    {seam : Seam (axes := axes) (mesh := mesh) (count :=
      count) (target := target) shared}
    (member : seam ∈ prepend shared left
      right coordinate roots tail) :
    (seam.left = left ∧ seam.right = right) ∨ seam ∈ tail := by
  unfold prepend at member
  split at member
  · exact Or.inr member
  · rcases Membership.mem_cons.mp member with rfl | member
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr member

/-- Prepending the actual junction preserves the exact original endpoint discrepancy in the seam sum. -/
theorem prepend_sum (shared : FaceSharedMeshes budgets numerics)
    (left right : LiftedFragment axes domains mesh source count target)
    (coordinate : left.last = right.first) (roots : Nonempty (NamedEquivalent left.lastName
      right.firstName))
    (tail : List (Seam (axes := axes) (mesh := mesh)
      (count := count) (target := target) shared)) :
    Basic.gaussianSum
      ((prepend shared left right
      coordinate roots tail).map Seam.value) =
      (SeamReadings.atPoint left) shared left.last -
        (SeamReadings.atPoint right) shared right.first +
        Basic.gaussianSum (tail.map
        Seam.value) := by
  unfold prepend
  split
  · rw [SeamReadings.atPoint_eq_of_chart shared ‹_› coordinate]
    ring1
  · rfl

/-- Prepending an actual junction adds at most one retained chart transition. -/
theorem prepend_length (shared : FaceSharedMeshes budgets numerics)
    (left right : LiftedFragment axes domains mesh source count target)
    (coordinate : left.last = right.first) (roots : Nonempty (NamedEquivalent left.lastName
      right.firstName))
    (tail : List (Seam (axes := axes) (mesh := mesh)
      (count := count) (target := target) shared)) :
    (prepend shared left right coordinate
      roots tail).length ≤ tail.length + 1 := by
  unfold prepend
  split
  · exact Nat.le_succ _
  · exact le_rfl

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.SeamReadings.Seam

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.SeamReadings.RootedWord

/-- A nonempty rooted word exposes the original first fragment's coordinate and root connection and exact remaining
tail. -/
theorem connection {piece : LiftedFragment axes domains mesh source count target}
    {pieces : List (LiftedFragment axes domains mesh source count target)}
    {first last : Data.Gaussian.Basic.Canonical} {firstName lastName : Gaussian.Name.Basic.Named}
    (word : LiftedFragment.RootedWord (piece :: pieces) first firstName last lastName) :
    first = piece.first ∧ Nonempty (NamedEquivalent firstName piece.firstName) ∧
      LiftedFragment.RootedWord pieces piece.last piece.lastName last lastName := by
  cases word with
  | cons _ coordinate roots tail => exact ⟨coordinate, roots, tail⟩

/-- An empty rooted word retains equality of its original endpoints and a root-name comparison. -/
theorem empty {first last : Data.Gaussian.Basic.Canonical} {firstName lastName : Gaussian.Name.Basic.Named}
    (word : LiftedFragment.RootedWord (axes := axes) (domains := domains) (mesh := mesh) (source := source) (count :=
      count) (target := target)
      [] first firstName last lastName) : first = last ∧ Nonempty (NamedEquivalent firstName
        lastName) := by
  cases word with
  | nil coordinate roots => exact ⟨coordinate, roots⟩

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.SeamReadings.RootedWord

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.SeamReadings

/-- Read each remaining chart transition once. The recursive parameter keeps the full original tail and the closing
connection to its first piece. -/
@[expose] def seamWalk (shared : FaceSharedMeshes budgets numerics)
    (first : LiftedFragment axes domains mesh source count target) :
    (current : LiftedFragment axes domains mesh source count target) →
    (pieces : List (LiftedFragment axes domains mesh source count target)) →
    LiftedFragment.RootedWord pieces current.last current.lastName first.first first.firstName → List
      (Seam (axes := axes) (mesh := mesh) (count :=
      count) (target := target) shared)
  | current, [], word => Seam.prepend shared current
    first (RootedWord.empty word).1
    (RootedWord.empty word).2 []
  | current, next :: rest, word => Seam.prepend shared
    current next (RootedWord.connection word).1
    (RootedWord.connection word).2.1
      (seamWalk shared first next rest
        (RootedWord.connection word).2.2)

/-- The retained transition sum equals the original fragment-tail sum with its actual endpoint readings. -/
theorem seamWalk_sum (shared : FaceSharedMeshes budgets numerics)
    (first : LiftedFragment axes domains mesh source count target) :
    ∀ (current : LiftedFragment axes domains mesh source count target)
      (pieces : List (LiftedFragment axes domains mesh source count target))
      (word : LiftedFragment.RootedWord pieces current.last current.lastName first.first first.firstName),
    Basic.gaussianSum
      ((seamWalk shared first current pieces word).map
      Seam.value) =
      (atPoint current) shared current.last +
        Basic.gaussianSum (pieces.map (fun piece => piece.value shared)) -
        (atPoint first) shared first.first
  | current, [], word => by
      rw [seamWalk,
        Seam.prepend_sum]
      change _ + 0 = _ + 0 - _
      ring1
  | current, next :: rest, word => by
      rw [seamWalk,
        Seam.prepend_sum,
        seamWalk_sum shared first next rest
        (RootedWord.connection word).2.2]
      change _ = (atPoint current) shared current.last +
        (next.value shared + Basic.gaussianSum _) - _
      rw [value_eq_atPoint next shared]
      ring1

/-- The retained transition walk has at most one seam for each original junction including closure. -/
theorem seamWalk_length (shared : FaceSharedMeshes budgets numerics)
    (first : LiftedFragment axes domains mesh source count target) :
    ∀ (current : LiftedFragment axes domains mesh source count target)
      (pieces : List (LiftedFragment axes domains mesh source count target))
      (word : LiftedFragment.RootedWord pieces current.last current.lastName first.first first.firstName),
      (seamWalk shared first current pieces word).length
        ≤ pieces.length + 1
  | current, [], word => Seam.prepend_length shared
    current first (RootedWord.empty word).1
    (RootedWord.empty word).2 []
  | current, next :: rest, word =>
      (Seam.prepend_length shared current next
        (RootedWord.connection word).1
        (RootedWord.connection word).2.1 _).trans
        (Nat.succ_le_succ (seamWalk_length
          shared first next rest (RootedWord.connection
          word).2.2))

/-- Both fragments of every actual retained seam belong to the original fragment list. -/
theorem seamWalk_members (shared : FaceSharedMeshes budgets numerics)
    (first : LiftedFragment axes domains mesh source count target)
    (originals : List (LiftedFragment axes domains mesh source count target)) (firstMem : first ∈ originals)
      :
    ∀ (current : LiftedFragment axes domains mesh source count target)
      (pieces : List (LiftedFragment axes domains mesh source count target))
      (word : LiftedFragment.RootedWord pieces current.last current.lastName first.first first.firstName),
      current ∈ originals → (∀ piece ∈ pieces, piece ∈ originals) →
      ∀ seam ∈ seamWalk shared first current pieces
        word, seam.left ∈ originals ∧ seam.right ∈ originals
  | current, [], word, currentMem, _, seam, member => by
      rcases Seam.prepend_member shared current first
        (RootedWord.empty word).1
        (RootedWord.empty word).2 [] member with pair |
        absent
      · exact ⟨pair.1 ▸ currentMem, pair.2 ▸ firstMem⟩
      · exact (List.not_mem_nil absent).elim
  | current, next :: rest, word, currentMem, remaining, seam, member => by
      rcases Seam.prepend_member shared current next
        (RootedWord.connection word).1
        (RootedWord.connection word).2.1 _ member with
        pair | member
      · exact ⟨pair.1 ▸ currentMem, pair.2 ▸ remaining next List.mem_cons_self⟩
      · exact seamWalk_members shared first
          originals firstMem next rest
          (RootedWord.connection word).2.2
          (remaining next List.mem_cons_self) (fun piece present => remaining piece (List.mem_cons_of_mem _ present))
            seam member

/-- Exact chart-transition reduction of one cached closed original word. -/
structure ClosedSeams (shared : FaceSharedMeshes budgets numerics)
    (pieces : List (LiftedFragment axes domains mesh source count target)) : Type 2 where
  /-- The cached ordered list of actual original chart-changing seams. -/ entries : List
    (Seam (axes := axes) (mesh := mesh) (count := count)
    (target := target) shared)
  /-- Both endpoints of every retained seam are actual members of the original fragment list. -/ entries_mem : ∀ seam ∈
    entries, seam.left ∈ pieces ∧ seam.right ∈ pieces
  /-- The cached number of retained chart transitions. -/ count : Nat
  /-- The transition count is exactly the cached seam-list length. -/ count_eq : count = entries.length
  /-- There are no more retained transitions than actual original fragments. -/ count_le : count ≤ pieces.length
  /-- The cached ordered actual seam discrepancies. -/ values : List Data.Gaussian.Basic.Canonical
  /-- The discrepancy list is exactly the readback of the retained seam entries. -/ values_eq : values = entries.map
    Seam.value
  /-- The cached complete actual chart-transition discrepancy. -/ sum : Data.Gaussian.Basic.Canonical
  /-- The discrepancy cache is exactly the Gaussian sum of the retained seam values. -/ sum_eq : sum =
    Basic.gaussianSum values
  /-- The seam sum equals the exact original closed fragment-word sum. -/ original_eq : sum =
    Basic.gaussianSum (pieces.map (fun piece => piece.value shared))

constructive_injectivity ClosedSeams

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.SeamReadings

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.SeamReadings.ClosedSeams

/-- Reduce the supplied original closed rooted word to its actual chart changes, retaining exact coverage, count and
total readback. -/
@[expose] def build (shared : FaceSharedMeshes budgets numerics)
    (pieces : List (LiftedFragment axes domains mesh source count target)) {point :
      Data.Gaussian.Basic.Canonical} {root : Gaussian.Name.Basic.Named}
    (word : LiftedFragment.RootedWord pieces point root point root) :
      ClosedSeams shared pieces := by
  cases pieces with
  | nil => exact ⟨[], fun _ member => (List.not_mem_nil member).elim, 0, rfl, le_rfl, [], rfl, 0, rfl, rfl⟩
  | cons first rest =>
      have head := (RootedWord.connection word)
      have closing : LiftedFragment.RootedWord (axes := axes) (domains := domains) (mesh := mesh) (source := source)
        (count := count) (target := target)
          [] point root first.first first.firstName := .nil head.1 head.2.1
      have tail : LiftedFragment.RootedWord rest first.last first.lastName first.first first.firstName := by
        simpa only [Append.append_nil, -eq_self, -iff_self] using head.2.2.append closing
      let entries := SeamReadings.seamWalk shared first first rest
        tail
      let values := entries.map Seam.value
      let sum := Basic.gaussianSum values
      refine ⟨entries, SeamReadings.seamWalk_members shared first
        (first :: rest) List.mem_cons_self first rest tail
        List.mem_cons_self (fun _ member => List.mem_cons_of_mem _ member), entries.length, rfl,
          SeamReadings.seamWalk_length shared first first rest tail,
          values, rfl, sum, rfl, ?_⟩
      have equal := SeamReadings.seamWalk_sum shared first first rest
        tail
      change sum = first.value shared + Basic.gaussianSum _
      rw [SeamReadings.value_eq_atPoint first shared]
      exact equal.trans (by ring1)

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Fragment.SeamReadings.ClosedSeams

end
