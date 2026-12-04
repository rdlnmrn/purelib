module

public import Purelib.Examples.Geometry.Sphere.ShellMesh.ActiveCut.Exterior.Anchors
public import Purelib.Examples.Geometry.Sphere.ShellMesh.ActiveCut.Exterior.Occurrences
import Purelib.Data.Fin
import Purelib.Data.Fin.Check
import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # A common ordered polynomial boundary for the whole original sphere patch -/

namespace Purelib.Examples.Geometry.Sphere.ShellMesh.ActiveCut.Exterior

open Purelib.Data.Fin (Check existsDecidable)
open Purelib.Data.Fin.Cyclic.Predecessor (cyclicSuccessor)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Sphere (equation)
open Purelib.Geometry.Surfaces.Implicit (MeshProposal SectionInput SectionMesh)
open Purelib.Geometry.Surfaces.Implicit.SectionInput (Prepared)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- Follow the original source orientation from one endpoint to the next, wrapping at the original start. -/
@[expose] public def next {extra : Nat} (position : Fin (extra + 1)) : Fin (extra + 1) :=
  cyclicSuccessor (Nat.zero_lt_succ extra) position

/-- The common names are in the whole original oriented boundary order.

The first and third groups use the same original three arcs under
reflection and reversal. The second group merges the two different
oblique cuts. The final two arcs already have the same original cuts.
-/
public def cycleAnchor (position : Fin 11) : Anchor :=
  let original := Anchor.original
  let reflected := fun index => (original index).reflect
  ([original 0, original 1, original 2, original 3, coarseDiagonal, refinedDiagonal, reflected 3,
    reflected 2, reflected 1, reflected 0, fixedDiagonal] : List Anchor).get position

/-- The actual coarse partition of the complete original boundary names. -/
@[expose] public def coarseNames (position : Fin 6) : Fin 11 :=
  ([0, 3, 4, 6, 9, 10] : List (Fin 11)).get position

/-- The actual refined partition of the same original boundary names. -/
@[expose] public def refinedNames (position : Fin 10) : Fin 11 :=
  ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10] : List (Fin 11)).get position

/-- The original coarse occurrence position supporting each common interval. -/
@[expose] public def coarseParent (segment : Fin 11) : Fin 6 :=
  ([0, 0, 0, 1, 2, 2, 3, 3, 3, 4, 5] : List (Fin 6)).get segment

/-- The original refined occurrence position supporting each common interval. -/
@[expose] public def refinedParent (segment : Fin 11) : Fin 10 :=
  ([0, 1, 2, 3, 3, 4, 5, 6, 7, 8, 9] : List (Fin 10)).get segment

/-- The actual directed occurrence covers both common interval endpoints in the unwrapped order. -/
@[expose] public def ContainsSegment {extra : Nat} (names : Fin (extra + 1) → Fin 11)
    (edge : Fin (extra + 1)) (segment : Fin 11) : Prop :=
  (names edge).val ≤ segment.val ∧
    segment.val + 1 ≤ if edge.val = extra then 11 else (names (next edge)).val

/-- Every common interval has its two actual enclosing original occurrence positions. -/
public theorem parentIntervals (segment : Fin 11) :
    ContainsSegment coarseNames (coarseParent segment) segment ∧
      ContainsSegment refinedNames (refinedParent segment) segment := by
  have all : ∀ k : Fin 11, ContainsSegment coarseNames (coarseParent k) k ∧
    ContainsSegment refinedNames (refinedParent k) k := by
    unfold ContainsSegment coarseNames coarseParent refinedNames refinedParent next
    decide +kernel
  exact all segment

/-- Choose a monotone ambient clock separately on each of the four actual original sides. -/
public def clock (segment : Fin 11) (point : Vector3 Rational) : Rational :=
  if segment.val < 3 then -point.t else if segment.val < 6 then point.s
  else if segment.val < 9 then point.t else -point.s

/-- The consecutive original root brackets are disjoint in the selected side direction. -/
@[expose] public def Separated (segment : Fin 11) : Prop :=
  let first := cycleAnchor segment
  let last := cycleAnchor (next segment)
  let read := clock segment
  first.bracket.interval.lower < first.bracket.interval.upper ∧
  last.bracket.interval.lower < last.bracket.interval.upper ∧
  max (read (first.point first.bracket.interval.lower)) (read (first.point first.bracket.interval.upper)) <
    min (read (last.point last.bracket.interval.lower)) (read (last.point last.bracket.interval.upper))

/-- Exact rational evaluations decide the directed separation of two original anchor brackets. -/
public instance (segment : Fin 11) : Decidable (Separated segment) := by
  unfold Separated
  infer_instance

/-- The directed scalar clock is affine along every original anchor line. -/
private theorem clock_affine (segment : Fin 11) (anchor : Anchor) (start finish weight : Rational) :
    clock segment (anchor.point (start + (finish - start) * weight)) =
      (1 - weight) * clock segment (anchor.point start) + weight * clock segment (anchor.point finish) := by
  have first := anchor.affineAt start finish weight 0
  have third := anchor.affineAt start finish weight 2
  change (anchor.point start).t + ((anchor.point finish).t - (anchor.point start).t) * weight =
    (anchor.point (start + (finish - start) * weight)).t at first
  change (anchor.point start).s + ((anchor.point finish).s - (anchor.point start).s) * weight =
    (anchor.point (start + (finish - start) * weight)).s at third
  unfold clock
  split
  · rw [← first]
    ring1
  · split
    · rw [← third]
      ring1
    · split
      · rw [← first]
        ring1
      · rw [← third]
        ring1

/-- Every sample in a positive-width anchor bracket has a clock between the two original endpoint readings. -/
private theorem clock_mem (segment : Fin 11) (anchor : Anchor) (parameter : Rational)
    (width : anchor.bracket.interval.lower < anchor.bracket.interval.upper)
    (within : anchor.bracket.interval.Contains parameter) :
    let lo := clock segment (anchor.point anchor.bracket.interval.lower)
    let hi := clock segment (anchor.point anchor.bracket.interval.upper)
    min lo hi ≤ clock segment (anchor.point parameter) ∧ clock segment (anchor.point parameter) ≤ max lo hi := by
  let first := anchor.bracket.interval.lower
  let last := anchor.bracket.interval.upper
  let w := (parameter - first) / (last - first)
  have gap : 0 < last - first := Arithmetic.sub_pos_direct width
  have low : 0 ≤ w := Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct within.1) gap.le
  have high : w ≤ 1 := by
    apply (Field.div_le_iff_pos gap).2
    rw [one_mul]
    exact Arithmetic.sub_le_sub_right_direct within.2 first
  have position : first + (last - first) * w = parameter := by
    unfold w
    rw [mul_comm (last - first), Fraction.Field.div_mul_cancel_of_ne _ _ gap.ne']
    ring1
  have blended := clock_affine segment anchor first last w
  rw [position] at blended
  let a := clock segment (anchor.point first)
  let b := clock segment (anchor.point last)
  have weight := Arithmetic.sub_nonneg_direct high
  have lower := Arithmetic.add_le_add_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.min_le_left a b) weight)
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.min_le_right a b) low)
  have upper := Arithmetic.add_le_add_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.le_max_left a b) weight)
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.le_max_right a b) low)
  have sum (c : Rational) : (1 - w) * c + w * c = c := by ring1
  rw [sum] at lower upper
  exact ⟨lower.trans_eq blended.symm, blended.trans_le upper⟩

/-- Every observation of the first named original root comes before every observation of the next. -/
public theorem Separated.samples {segment : Fin 11} (saved : Separated segment) {first last : Rational}
    (firstFits : (cycleAnchor segment).bracket.interval.Contains first)
    (lastFits : (cycleAnchor (next segment)).bracket.interval.Contains last) :
    clock segment ((cycleAnchor segment).point first) < clock segment ((cycleAnchor (next segment)).point last) :=
  (clock_mem segment (cycleAnchor segment) first saved.1 firstFits).2.trans_lt
    (saved.2.2.trans_le (clock_mem segment (cycleAnchor (next segment)) last saved.2.1 lastFits).1)

variable {box : Box} {input : SectionInput box} {prepared : Prepared input equation}
  {proposal : MeshProposal prepared.flat.source} {extra : Nat}

/-- An actual selected paired orientation is on the exterior of the selected original patch. -/
@[expose] public def Exposed (mesh : SectionMesh proposal) (leaves : List Nat) (selected : Occurrence mesh) : Prop :=
  InLeaves mesh leaves (corner mesh selected) ∧ ¬ InLeaves mesh leaves (corner mesh (selected.1, !selected.2))

/-- Check both actual original incident faces of the paired side. -/
public instance (mesh : SectionMesh proposal) (leaves : List Nat) (selected : Occurrence mesh) :
    Decidable (Exposed mesh leaves selected) := by
  unfold Exposed
  infer_instance

/-- The paired occurrence uses the two exact retained polynomial anchors at its mesh vertices. -/
@[expose] public def Between (mesh : SectionMesh proposal) (selected : Occurrence mesh) (first last : Anchor) : Prop :=
  let c := corner mesh selected
  let begin := ambientEdge mesh c.edge.start
  let finish := ambientEdge mesh c.edge.finish
  first.Carries begin.1 begin.2 ∧ last.Carries finish.1 finish.2

/-- Decide both retained original ambient edge placements. -/
public instance (mesh : SectionMesh proposal) (selected : Occurrence mesh) (first last : Anchor) :
    Decidable (Between mesh selected first last) := by
  unfold Between
  infer_instance

/-- Every exposed occurrence of the original patch is represented at an actual position of the supplied cycle. -/
@[expose] public def Enumerated (mesh : SectionMesh proposal) (leaves : List Nat)
    (entries : Fin (extra + 1) → Occurrence mesh) (index : Fin mesh.owner.internalEdges.length) : Prop :=
  ∀ side : Bool, Exposed mesh leaves (index, side) →
    ∃ position, (entries position).1 = index ∧ (entries position).2 = side

/-- Decide coverage of this original cell through its two actual orientations. -/
public instance (mesh : SectionMesh proposal) (leaves : List Nat)
    (entries : Fin (extra + 1) → Occurrence mesh) (index : Fin mesh.owner.internalEdges.length) :
    Decidable (Enumerated mesh leaves entries index) := by
  unfold Enumerated
  letI (side : Bool) :
      Decidable (∃ position, (entries position).1 = index ∧ (entries position).2 = side) :=
    existsDecidable (extra + 1) _
  infer_instance

/-- The complete directed original mesh boundary with placements on the common polynomial cycle. -/
public structure Cycle (mesh : SectionMesh proposal) (leaves : List Nat) (entries : Fin (extra + 1) → Occurrence mesh)
    (names : Fin (extra + 1) → Fin 11) : Prop where
  /-- Each selected actual paired orientation is on the original patch boundary. -/
  sides : ∀ position, Exposed mesh leaves (entries position) ∧
    Between mesh (entries position) (cycleAnchor (names position)) (cycleAnchor (names (next position)))
  /-- The exact original vertex indices join every consecutive occurrence including the last. -/
  closed : ∀ position, (corner mesh (entries position)).edge.finish =
    (corner mesh (entries (next position))).edge.start
  /-- The actual original patch has no omitted oriented paired side. -/
  complete : ∀ index, Enumerated mesh leaves entries index

set_option genInjectivity false in
/-- Failure returns the exact original location where the complete exterior check stops. -/
public inductive CycleCheck (mesh : SectionMesh proposal) (leaves : List Nat)
    (entries : Fin (extra + 1) → Occurrence mesh) (names : Fin (extra + 1) → Fin 11) where
  /-- An actual source side or one of its original anchor carriers fails. -/
  | side (position : Fin (extra + 1)) (failure : ¬ (Exposed mesh leaves (entries position) ∧
      Between mesh (entries position) (cycleAnchor (names position)) (cycleAnchor (names (next position)))))
  /-- The selected boundary word does not join its two original vertex positions. -/
  | openEnd (position : Fin (extra + 1))
      (failure : (corner mesh (entries position)).edge.finish ≠ (corner mesh (entries (next position))).edge.start)
  /-- An original exterior edge was omitted from the displayed cycle. -/
  | omitted (index : Fin mesh.owner.internalEdges.length) (failure : ¬ Enumerated mesh leaves entries index)
  /-- The actual checked original cycle. -/
  | checked (saved : Cycle mesh leaves entries names)

/-- Check the exact complete directed region boundary of the actual original incidence. -/
public def checkCycle (mesh : SectionMesh proposal) (leaves : List Nat)
    (entries : Fin (extra + 1) → Occurrence mesh) (names : Fin (extra + 1) → Fin 11) :
    CycleCheck mesh leaves entries names :=
  match Check.check (fun index => Exposed mesh leaves (entries index) ∧
    Between mesh (entries index) (cycleAnchor (names index)) (cycleAnchor (names (next index)))) with
  | .invalid index failure => .side index failure
  | .valid sides =>
    match Check.check (fun index =>
      (corner mesh (entries index)).edge.finish = (corner mesh (entries (next index))).edge.start) with
    | .invalid index failure => .openEnd index failure
    | .valid closed =>
      match Check.check (Enumerated mesh leaves entries) with
      | .invalid index failure => .omitted index failure
      | .valid complete => .checked ⟨sides, closed, complete⟩

end Purelib.Examples.Geometry.Sphere.ShellMesh.ActiveCut.Exterior
