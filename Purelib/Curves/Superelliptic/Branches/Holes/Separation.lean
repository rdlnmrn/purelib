module

public import Purelib.Curves.Superelliptic.Branches.Holes
public import Purelib.Curves.Superelliptic.Branches.MeshCoords
public import Purelib.Geometry.Rational.Box.Segment
import Purelib.Geometry.Rational.Box.Separation.Certificate
import Purelib.Data.Rat.List.Minimum
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Flatten
import Purelib.Data.List.Nodup
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic

/-!
# Retained affine separation on the original hole boundary

Each original signed edge retains its coordinate hull. Every ordered pair
stores the original box check, including absent strict coordinate gaps.
One scalar summary reads those same certificates and retains a positive
common squared gap for all successful pairs. An absent pair proves that
these two hulls have no strict coordinate separation.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.List.Minimum.Maximality
  (positiveMinimum positiveMinimum_pos positiveMinimum_le_of_mem)
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary

namespace Separation

/-- One retained coordinate hull for every original signed boundary key. -/
abbrev Boxes (boundary : exteriors.HoleBoundary neighbors hole) : Type 1 :=
  DependentVector fun position : Fin boundary.keys.length =>
    {box : Box // box = Box.segmentHull (boundary.keys[position.val]'position.isLt).1
      (boundary.keys[position.val]'position.isLt).2}

/-- The complete original box-check result for every ordered pair of retained boundary hulls. -/
abbrev Pairs (boundary : exteriors.HoleBoundary neighbors hole) (boxes : Boxes boundary) : Type 2 :=
  DependentVector fun first : Fin boundary.keys.length =>
    DependentVector fun last : Fin boundary.keys.length =>
      {result : Option (Box.SeparationCertificate (boxes.get first).val (boxes.get last).val) //
        result = Box.separationCertificate? (boxes.get first).val (boxes.get last).val}

/-- A positive scalar summary of one original pair check, with neutral value one when its hulls have no strict gap. -/
@[expose] def weight {first last : Box} : Option (Box.SeparationCertificate first last) → Fraction.Rational
  | none => 1
  | some certificate => certificate.gap ^ 2

/-- Every pair summary is positive, including the neutral summary of an absent strict gap. -/
theorem weight_positive {first last : Box} (result : Option (Box.SeparationCertificate first last)) :
    0 < weight result := by
  cases result with
  | none => exact (by decide : (0 : Fraction.Rational) < 1)
  | some certificate => exact Fraction.Order.Arithmetic.pow_pos_direct certificate.positive 2

/-- The ordered scalar word reading every actual retained pair-check result once. -/
@[expose] def readings (boundary : exteriors.HoleBoundary neighbors hole) {boxes : Boxes boundary}
    (pairs : Pairs boundary boxes) : List Fraction.Rational :=
  (List.ofFn fun first : Fin boundary.keys.length => first).flatMap fun first =>
    let row := pairs.get first
    List.ofFn fun last : Fin boundary.keys.length => weight (row.get last).val

/-- Every retained pair summary occurs in the same complete scalar word. -/
theorem weight_mem (boundary : exteriors.HoleBoundary neighbors hole) {boxes : Boxes boundary}
    (pairs : Pairs boundary boxes) (first last : Fin boundary.keys.length) :
    weight ((pairs.get first).get last).val ∈ readings boundary pairs :=
  List.Flatten.mem_flatMap.mpr ⟨first, List.OfFn.Basic.mem_ofFn.mpr ⟨first, rfl⟩,
    List.OfFn.Basic.mem_ofFn.mpr ⟨last, rfl⟩⟩

/-- Every scalar in the complete retained pair word is positive. -/
theorem readings_positive (boundary : exteriors.HoleBoundary neighbors hole) {boxes : Boxes boundary}
    (pairs : Pairs boundary boxes) : ∀ value ∈ readings boundary pairs, 0 < value := by
  intro value member
  rcases List.Flatten.mem_flatMap.mp member with ⟨first, _included, member⟩
  rcases List.OfFn.Basic.mem_ofFn.mp member with ⟨last, same⟩
  exact same ▸ weight_positive ((pairs.get first).get last).val

end Separation

set_option genInjectivity false in
/-- Original boundary hulls, complete ordered pair checks and their retained common positive squared-gap summary.

The original boundary remains the owner. Both successful and absent pair
checks retain their exact original hulls and check identities. The scalar
word reads the stored checks once, and the common bound is the minimum of
that same word with initial bound one.
-/
structure Separation (boundary : exteriors.HoleBoundary neighbors hole) : Type 2 where
  /-- The retained coordinate hulls for every boundary edge. -/
  boxes : Separation.Boxes boundary
  /-- The retained pairwise separation checks on the stored hulls. -/
  pairs : Separation.Pairs boundary boxes
  /-- The retained scalar gap readings extracted from the pair checks. -/
  valuesData : {values : List Fraction.Rational // values = Separation.readings boundary pairs}
  /-- The retained positive minimum across all stored gap readings. -/
  boundData : {bound : Fraction.Rational // bound = positiveMinimum valuesData.val}

namespace Separation

variable {boundary : exteriors.HoleBoundary neighbors hole}

/-- Read the same retained coordinate hull of an original boundary occurrence. -/
@[expose] def box (separation : Separation boundary) (position : Fin boundary.keys.length) : Box :=
  (separation.boxes.get position).val

/-- The retained hull encloses precisely the two original coordinate readings at that boundary position. -/
theorem box_eq (separation : Separation boundary) (position : Fin boundary.keys.length) :
    separation.box position = Box.segmentHull (boundary.keys[position.val]'position.isLt).1
      (boundary.keys[position.val]'position.isLt).2 := (separation.boxes.get position).property

/-- Read the actual stored check for two original boundary occurrences. -/
@[expose] def pair (separation : Separation boundary) (first last : Fin boundary.keys.length) :
    Option (Box.SeparationCertificate (separation.box first) (separation.box last)) :=
  ((separation.pairs.get first).get last).val

/-- The stored result is the original finite box check on those same retained hulls. -/
theorem pair_eq (separation : Separation boundary) (first last : Fin boundary.keys.length) :
    separation.pair first last = Box.separationCertificate? (separation.box first) (separation.box last) :=
  ((separation.pairs.get first).get last).property

/-- An absent stored gap proves that the same two hulls have no strict coordinate separation. -/
theorem pair_none (separation : Separation boundary) (first last : Fin boundary.keys.length)
    (absent : separation.pair first last = none) : ¬(separation.box first).Separated (separation.box last) :=
  fun separated => Box.separationCertificate?_ne_none separated ((separation.pair_eq first last).symm.trans absent)

/-- An absent affine hull gap identifies the original boundary position or one actual directed endpoint join.

The retained hull identities transport the negative check to the same
original signed occurrences. Reversing their keys gives the original proper
rectangle perimeter, whose complete hull classification supplies the edge
or endpoint equality. The duplicate-free retained word identifies positions
when both original keys agree.
-/
theorem pair_none_classification (separation : Separation boundary) (first last : Fin boundary.keys.length)
    (absent : separation.pair first last = none) :
    first = last ∨ (boundary.occurrence first).key.2 = (boundary.occurrence last).key.1 ∨
      (boundary.occurrence last).key.2 = (boundary.occurrence first).key.1 := by
  have hull (position : Fin boundary.keys.length) :
      separation.box position = Box.segmentHull (boundary.occurrence position).key.1
        (boundary.occurrence position).key.2 :=
    (separation.box_eq position).trans
      (congrArg (fun edge : PreparedBoxBoundary.Edge => Box.segmentHull edge.1 edge.2) (boundary.key_eq position).symm)
  have notSeparated : ¬(Box.segmentHull (boundary.occurrence first).key.1 (boundary.occurrence first).key.2).Separated
      (Box.segmentHull (boundary.occurrence last).key.1 (boundary.occurrence last).key.2) := by
    intro separated
    exact separation.pair_none first last absent
      (Eq.mpr (congrArg₂ (fun left right : Box => left.Separated right) (hull first) (hull last)) separated)
  have notSwapped :
      ¬(Box.segmentHull (boundary.occurrence first).key.2 (boundary.occurrence first).key.1).Separated
        (Box.segmentHull (boundary.occurrence last).key.2 (boundary.occurrence last).key.1) := by
    intro separated
    exact notSeparated (Eq.mp (congrArg₂ (fun left right : Box => left.Separated right)
      (Box.segmentHull_swap _ _) (Box.segmentHull_swap _ _)) separated)
  have classified := PreparedBoxBoundary.boundaryEdges_of_not_separated cells.depth
    (faces.holes[hole.val]'hole.isLt).cell.box (faces.holes[hole.val]'hole.isLt).cell.box_proper
    (boundary.key_hole_member first) (boundary.key_hole_member last) notSwapped
  rcases classified with same | backward | forward
  · have original : (boundary.occurrence first).key = (boundary.occurrence last).key := congrArg Prod.swap same
    have keys := (boundary.key_eq first).symm.trans (original.trans (boundary.key_eq last))
    exact Or.inl (Fin.ext (List.Nodup.getElem_index_injective boundary.keys_nodup first.isLt last.isLt keys))
  · exact Or.inr (Or.inr backward.symm)
  · exact Or.inr (Or.inl forward.symm)

/-- Read the same complete scalar word summarized by this boundary bank. -/
@[expose] def values (separation : Separation boundary) : List Fraction.Rational := separation.valuesData.val

/-- The stored scalar word reads the complete original pair matrix. -/
theorem values_eq (separation : Separation boundary) :
    separation.values = readings boundary separation.pairs := separation.valuesData.property

/-- Read the original bank's retained common squared-gap lower bound. -/
@[expose] def bound (separation : Separation boundary) : Fraction.Rational := separation.boundData.val

/-- The stored common bound is the original finite minimum of the same scalar word. -/
theorem bound_eq (separation : Separation boundary) : separation.bound = positiveMinimum separation.values :=
  separation.boundData.property

/-- The common retained squared-gap summary is strictly positive. -/
theorem positive (separation : Separation boundary) : 0 < separation.bound := by
  rewrite [separation.bound_eq, separation.values_eq]
  exact positiveMinimum_pos _ (readings_positive boundary separation.pairs)

/-- The common summary is bounded by the actual scalar reading of every original ordered pair. -/
theorem bound_le_pair (separation : Separation boundary) (first last : Fin boundary.keys.length) :
    separation.bound ≤ weight (separation.pair first last) := by
  rewrite [separation.bound_eq, separation.values_eq]
  exact positiveMinimum_le_of_mem (weight_mem boundary separation.pairs first last)

/-- Every point of an original boundary edge remains in its same retained coordinate hull. -/
theorem point_inside (separation : Separation boundary) (position : Fin boundary.keys.length)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    (separation.box position).Contains ((boundary.occurrence position).point time) := by
  rewrite [separation.box_eq, Occurrence.point_eq, boundary.key_eq]
  exact Box.segmentHull_contains_line _ _ unit

/-- A successful original pair check gives the common lower bound throughout both complete affine edges. -/
theorem distance_lower (separation : Separation boundary) (first last : Fin boundary.keys.length)
    {certificate : Box.SeparationCertificate (separation.box first) (separation.box last)}
    (found : separation.pair first last = some certificate)
    {firstTime lastTime : Fraction.Rational} (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1)
    (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    separation.bound ≤ Gaussian.Norm.Basic.normSq
      ((boundary.occurrence first).point firstTime - (boundary.occurrence last).point lastTime) := by
  have lower := separation.bound_le_pair first last
  have reading := congrArg (fun result => weight result) found
  have scalar : weight (some certificate) = certificate.gap ^ 2 := rfl
  exact (lower.trans_eq (reading.trans scalar)).trans
    (certificate.lower (separation.point_inside first firstUnit) (separation.point_inside last lastUnit))

/-- Materialize every original hull and ordered pair check once before retaining their one common summary.

Each right-entry callback receives its already retained left hull and reads
only the original right hull. The scalar word and minimum consume those
same stored pair results and perform no additional separation checks.
-/
def ofBoundary (boundary : exteriors.HoleBoundary neighbors hole) : Separation boundary :=
  let boxes : Boxes boundary := DependentVector.ofFn fun position =>
    let edge := boundary.keys[position.val]'position.isLt
    ⟨Box.segmentHull edge.1 edge.2, rfl⟩
  let pairs : Pairs boundary boxes := DependentVector.ofFn fun first =>
    let left := (boxes.get first).val
    DependentVector.ofFn fun last =>
      ⟨Box.separationCertificate? left (boxes.get last).val, rfl⟩
  let values := readings boundary pairs
  let bound := positiveMinimum values
  ⟨boxes, pairs, ⟨values, rfl⟩, ⟨bound, rfl⟩⟩

end Separation

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
