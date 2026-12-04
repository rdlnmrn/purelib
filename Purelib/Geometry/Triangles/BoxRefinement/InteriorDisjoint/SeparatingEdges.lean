module

public import Purelib.Geometry.Triangles.BoxRefinement.InteriorDisjoint
public import Purelib.Geometry.Triangles.BoxRefinement.LineCuts
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Fin
import Purelib.Data.Fin.Check
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Plane.Point.Affine
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Tactic.Ring

/-! # Finite oriented-edge certificates for strict separation of original triangles -/

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Fin renaming Check → FiniteCheck
open Purelib.Data.Fin (divNat divNat_mkDivMod modNat modNat_mkDivMod)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The signed line value at an actual planar query. Reversing the line reverses its sign. -/
@[expose] public def edgeSide (edge : Canonical × Canonical) (query : Point Rational) : Rational :=
  positionDeterminant (displacement (point edge.1) (point edge.2)) (displacement (point edge.1) query)

/-- A normalized affine combination reads the weighted combination of its line values. -/
public theorem edgeSide_combination (edge : Canonical × Canonical) {p q r : Point Rational} {a b c : Rational}
    (normalized : a + b + c = 1) :
    edgeSide edge (Affine.affineCombinationThree a p b q c r) =
      a * edgeSide edge p + b * edgeSide edge q + c * edgeSide edge r := by
  let start := point edge.1
  let finish := point edge.2
  let combined := a * edgeSide edge p + b * edgeSide edge q + c * edgeSide edge r
  let offset := start.x * (finish.y - start.y) - start.y * (finish.x - start.x)
  have identity : edgeSide edge (Affine.affineCombinationThree a p b q c r) =
      combined + (1 - (a + b + c)) * offset := by
    dsimp only [combined, offset, start, finish, edgeSide, displacement, positionDeterminant,
      Affine.affineCombinationThree]
    ring1
  change edgeSide edge (Affine.affineCombinationThree a p b q c r) = combined
  rw [identity, normalized]
  ring1

/-- One original directed side puts the strict first interior outside the closed second triangle.

The first corners have nonnegative side values and at least one is
strictly positive. The second corners have nonpositive side values.
A shared edge or vertex is allowed.
-/
@[expose] public def SeparatingEdge (first last : CoordinateTriangle) (edge : Canonical × Canonical) : Prop :=
  let side := fun vertex => edgeSide edge (point vertex)
  (0 ≤ side first.first ∧ 0 ≤ side first.second ∧ 0 ≤ side first.third) ∧
    (0 < side first.first ∨ 0 < side first.second ∨ 0 < side first.third) ∧
    (side last.first ≤ 0 ∧ side last.second ≤ 0 ∧ side last.third ≤ 0)

private instance separatingEdgeDecidable (first last : CoordinateTriangle) (edge : Canonical × Canonical) :
    Decidable (SeparatingEdge first last edge) := by
  unfold SeparatingEdge
  infer_instance

private theorem sum_nonneg {a b : Rational} (first : 0 ≤ a) (last : 0 ≤ b) : 0 ≤ a + b :=
  (Fraction.Field.zero_add (0 : Rational)).symm.trans_le (Arithmetic.add_le_add_direct first last)

private theorem sum_nonpos {a b : Rational} (first : a ≤ 0) (last : b ≤ 0) : a + b ≤ 0 :=
  (Arithmetic.add_le_add_direct first last).trans_eq (Fraction.Field.zero_add _)

private theorem product_nonpos {weight value : Rational} (nonneg : 0 ≤ weight) (nonpos : value ≤ 0) :
    weight * value ≤ 0 :=
  (Arithmetic.mul_le_mul_of_nonneg_left_direct nonpos nonneg).trans_eq (Fraction.Field.mul_zero_direct _)

/-- A checked separating edge excludes every point of the first strict interior from the second closed triangle. -/
public theorem SeparatingEdge.not_contains {first last : CoordinateTriangle} {edge : Canonical × Canonical}
    (saved : SeparatingEdge first last edge) (inner : FaceInterior first) :
    ¬ FaceContains last inner.point := by
  let side := fun vertex => edgeSide edge (point vertex)
  have inside : 0 < edgeSide edge inner.point := by
    rw [inner.point_eq, edgeSide_combination edge inner.normalized]
    have a : 0 ≤ inner.firstWeight * side first.first :=
      Arithmetic.mul_nonneg_direct inner.firstPositive.le saved.1.1
    have b : 0 ≤ inner.secondWeight * side first.second :=
      Arithmetic.mul_nonneg_direct inner.secondPositive.le saved.1.2.1
    have c : 0 ≤ inner.thirdWeight * side first.third :=
      Arithmetic.mul_nonneg_direct inner.thirdPositive.le saved.1.2.2
    rcases saved.2.1 with firstPositive | secondPositive | thirdPositive
    · exact Arithmetic.add_pos_of_pos_of_nonneg_direct
        (Arithmetic.add_pos_of_pos_of_nonneg_direct (Arithmetic.mul_pos_direct inner.firstPositive firstPositive) b) c
    · exact Arithmetic.add_pos_of_pos_of_nonneg_direct
        (Arithmetic.add_pos_of_nonneg_of_pos_direct a (Arithmetic.mul_pos_direct inner.secondPositive secondPositive)) c
    · exact Arithmetic.add_pos_of_nonneg_of_pos_direct (sum_nonneg a b)
        (Arithmetic.mul_pos_direct inner.thirdPositive thirdPositive)
  intro member
  obtain ⟨a, b, c, aNonneg, bNonneg, cNonneg, normalized, read⟩ := member
  have outside : edgeSide edge inner.point ≤ 0 := by
    rw [← read, edgeSide_combination edge normalized]
    exact sum_nonpos (sum_nonpos (product_nonpos aNonneg saved.2.2.1)
      (product_nonpos bNonneg saved.2.2.2.1)) (product_nonpos cNonneg saved.2.2.2.2)
  exact (inside.trans_le outside).false

/-- Try both directions of each original edge of each of the two triangles. -/
public def separatingCandidates (first last : CoordinateTriangle) : List (Canonical × Canonical) :=
  [(first.first, first.second), (first.second, first.first),
   (first.second, first.third), (first.third, first.second),
   (first.third, first.first), (first.first, first.third),
   (last.first, last.second), (last.second, last.first),
   (last.second, last.third), (last.third, last.second),
   (last.third, last.first), (last.first, last.third)]

set_option genInjectivity false in
/-- The finite set of original directed edges either yields a separator or retains the unfulfilled tests. -/
public inductive SeparationAttempt (first last : CoordinateTriangle) where
  /-- The retained edge passes all original corner side tests. -/
  | separated (edge : Fin (separatingCandidates first last).length)
      (valid : SeparatingEdge first last ((separatingCandidates first last).get edge))
  /-- Every retained candidate failed at least one required corner side test. -/
  | unresolved
      (missing : ∀ edge : Fin (separatingCandidates first last).length,
        ¬ SeparatingEdge first last ((separatingCandidates first last).get edge))

/-- Compute finite exact separation from the two actual original corner lists. -/
public def SeparationAttempt.inspect (first last : CoordinateTriangle) : SeparationAttempt first last := by
  let check (edge : Fin (separatingCandidates first last).length) :=
    SeparatingEdge first last ((separatingCandidates first last).get edge)
  letI : DecidablePred check := fun edge => separatingEdgeDecidable _ _ _
  match FiniteCheck.check (fun edge => ¬ check edge) with
  | .valid missing => exact .unresolved missing
  | .invalid edge rejected =>
    if valid : check edge then exact .separated edge valid
    else exact (rejected valid).elim

set_option genInjectivity false in
/-- One ordered pair keeps either its original index equality or its actual separation attempt. -/
public inductive SeparationPair {count : Nat} (faces : Fin count → CoordinateTriangle) (first last : Fin count) where
  /-- The exact same original face is read twice. -/
  | same (equal : first = last)
  /-- The distinct original faces retain their inspected directed edges. -/
  | different (distinct : first ≠ last) (attempt : SeparationAttempt (faces first) (faces last))

namespace SeparationPair

variable {count : Nat} {faces : Fin count → CoordinateTriangle} {first last : Fin count}

/-- The original pair is accepted when it is identical or has a checked separating edge. -/
@[expose] public def Complete : SeparationPair faces first last → Prop
  | .same _ => True
  | .different _ (.separated _ _) => True
  | .different _ (.unresolved _) => False

private instance completeDecidable (pair : SeparationPair faces first last) : Decidable pair.Complete :=
  match pair with
  | .same _ => isTrue True.intro
  | .different _ (.separated _ _) => isTrue True.intro
  | .different _ (.unresolved _) => isFalse id

/-- Read the exact original separator candidate of a completed distinct pair. -/
public def lineIndex (pair : SeparationPair faces first last) (checked : pair.Complete) (distinct : first ≠ last) :
    { index : Fin (separatingCandidates (faces first) (faces last)).length //
      SeparatingEdge (faces first) (faces last) ((separatingCandidates (faces first) (faces last)).get index) } :=
  match pair, checked with
  | .same equal, _ => False.elim (distinct equal)
  | .different _ (.separated index saved), _ => ⟨index, saved⟩
  | .different _ (.unresolved _), failed => False.elim failed

/-- In a completed pair, a strict interior point in the second closed triangle identifies the original face. -/
public theorem index_eq (pair : SeparationPair faces first last) (checked : pair.Complete)
    (inner : FaceInterior (faces first)) (inside : FaceContains (faces last) inner.point) : first = last := by
  cases pair with
  | same equal => exact equal
  | different _ attempt =>
    cases attempt with
    | separated _ proof => exact (proof.not_contains inner inside).elim
    | unresolved _ => exact checked.elim

end SeparationPair

/-- The exact bank of all ordered original face pairs, in their original separate index orders. -/
public abbrev SeparationScan {count : Nat} (faces : Fin count → CoordinateTriangle) :=
  DependentVector fun first : Fin count => DependentVector fun last : Fin count => SeparationPair faces first last

namespace SeparationScan

variable {count : Nat} {faces : Fin count → CoordinateTriangle}

/-- Compare each original distinct pair and retain the whole original finite outcome bank. -/
public def build (faces : Fin count → CoordinateTriangle) : SeparationScan faces :=
  DependentVector.ofFn fun first => DependentVector.ofFn fun last =>
    if equal : first = last then .same equal
    else .different equal (SeparationAttempt.inspect (faces first) (faces last))

set_option genInjectivity false in
/-- An ordered pair scan either certifies every actual pair or retains an unresolved original pair. -/
public inductive Outcome (scan : SeparationScan faces) where
  /-- All original pairs met their individual condition. -/
  | complete (checked : ∀ first last, ((scan.get first).get last).Complete)
  /-- The specified ordered pair retains unsuccessful edge tests. -/
  | unresolved (first last : Fin count) (missing : ¬ ((scan.get first).get last).Complete)

/-- Inspect the actual saved ordered pairs, preserving the first unfinished pair and the whole bank. -/
public def verify (scan : SeparationScan faces) : Outcome scan :=
  match FiniteCheck.check (fun index : Fin (count * count) =>
      ((scan.get (divNat index)).get (modNat index)).Complete) with
  | .valid ready => .complete (fun first last => by
      have found := ready (Fin.mkDivMod first last)
      rw [divNat_mkDivMod, modNat_mkDivMod] at found
      exact found)
  | .invalid index missing => .unresolved (divNat index) (modNat index) missing

/-- The retained completed scan supplies the exact original strict-interior uniqueness condition. -/
public theorem separated (scan : SeparationScan faces) (checked : ∀ first last, ((scan.get first).get last).Complete)
    (first last : Fin count) (inner : FaceInterior (faces first)) (inside : FaceContains (faces last) inner.point) :
    first = last :=
  ((scan.get first).get last).index_eq (checked first last) inner inside

end SeparationScan

end Purelib.Geometry.Triangles.BoxRefinement
