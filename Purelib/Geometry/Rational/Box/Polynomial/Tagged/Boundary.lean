module
import Purelib.Data.List.Map

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Observation
public import Purelib.Geometry.Rational.Box.Enlargement
public import Purelib.Geometry.Rational.Box.Boundary.Curve.Request
import Purelib.Geometry.Rational.Box.Separation
import Purelib.Geometry.Rational.Box.Bounds.Diameter
import Purelib.Data.List.Filter
import Purelib.Data.List.Reverse
import Purelib.Data.List.Fold
import Purelib.Tactic.Ring

/-! # Boundary-affected original mesh samples

Closed coordinate overlap selects the original observation entries, including
leaves meeting collapsed boxes or sharing a cut edge with a cover box.
-/

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List

/-- Test whether a closed box meets any box in the ordered finite cover. -/
@[expose] def meetsCover (box : Box) (cover : List Box) : Bool :=
  cover.any fun candidate => !(decide (box.Separated candidate))

/-- A leaf meets a concatenated cover exactly when it meets one of the two ordered covers. -/
theorem meetsCover_append (leaf : Box) (left right : List Box) :
    meetsCover leaf (left ++ right) = (meetsCover leaf left || meetsCover leaf right) := by
  induction left with
  | nil => rfl
  | cons head tail ih =>
      change (!(decide (leaf.Separated head)) || meetsCover leaf (tail ++ right)) =
        ((!(decide (leaf.Separated head)) || meetsCover leaf tail) || meetsCover leaf right)
      rewrite [ih]
      cases decide (leaf.Separated head) <;> rfl

/-- A clear box has a strict coordinate gap from every original cover occurrence. -/
theorem separated_of_meetsCover_false (box : Box) {cover : List Box}
    (clear : meetsCover box cover = false) {candidate : Box} (member : candidate ∈ cover) :
    box.Separated candidate := by
  induction cover with
  | nil => cases member
  | cons head rest ih =>
      change (!(decide (box.Separated head)) || meetsCover box rest) = false at clear
      have both := Bool.or_eq_false_iff.mp clear
      cases member with
      | head =>
          apply of_decide_eq_true
          cases reading : decide (box.Separated candidate) with
          | false =>
              rw [reading] at both
              exact Bool.noConfusion both.1
          | true => rfl
      | tail _ tailMember => exact ih both.2 tailMember

/-- Separation from each original cover occurrence makes its Boolean cover test false. -/
theorem meetsCover_false_of_separated (box : Box) {cover : List Box}
    (separated : ∀ candidate ∈ cover, box.Separated candidate) : meetsCover box cover = false := by
  induction cover with
  | nil => rfl
  | cons head rest ih =>
      change (!(decide (box.Separated head)) || meetsCover box rest) = false
      rw [decide_eq_true (separated head (.head _)),
        ih (fun candidate member => separated candidate (.tail head member))]
      rfl

/-- Select original cached samples meeting the cover, in original mesh order.

Each occurrence is selected once regardless of how many cover boxes meet it;
the original sample retains its box, tag, weight and source reading.
-/
@[expose] def Observation.boundarySamples {box : Box} {mesh : Mesh box}
    {source : Canonical → Rational} (observation : Observation mesh source)
    (cover : List Box) : List (Sample source) :=
  observation.samples.filter fun sample => meetsCover sample.box cover

/-- A cover hit at a bounded original observation index selects that exact cached sample.

The same sample contributes its original box, tag, weight and reading to
the once-selected boundary word.
-/
theorem Observation.sample_mem_boundarySamples {box : Box} {mesh : Mesh box}
    {source : Canonical → Rational} (observation : Observation mesh source)
    (index : Fin observation.samples.length) {cover : List Box}
    (overlap : meetsCover (observation.samples.get index).box cover = true) :
    observation.samples.get index ∈ observation.boundarySamples cover :=
  Filter.mem_filter.mpr ⟨List.getElem_mem index.isLt, overlap⟩

/-- The partition scan preserves both original filtered orders after its accumulated prefixes. -/
private theorem partition_samples {source : Canonical → Rational} (test : Sample source → Bool) :
    ∀ (remaining selected clear : List (Sample source)),
      List.partition.loop test remaining (selected, clear) =
        (selected.reverse ++ remaining.filter test, clear.reverse ++ remaining.filter (fun sample => !test sample))
  | [], selected, clear => by
      change (selected.reverse, clear.reverse) = (selected.reverse ++ [], clear.reverse ++ [])
      rewrite [List.append_nil, List.append_nil]
      rfl
  | sample :: remaining, selected, clear => by
      rewrite [List.partition.loop.eq_2, Filter.filter_cons, Filter.filter_cons]
      cases test sample
      · change List.partition.loop test remaining (selected, sample :: clear) =
          (selected.reverse ++ remaining.filter test,
            clear.reverse ++ sample :: remaining.filter (fun sample => !test sample))
        rewrite [partition_samples test remaining selected (sample :: clear), Reverse.reverse_cons, List.append_assoc]
        rfl
      · change List.partition.loop test remaining (sample :: selected, clear) =
          (selected.reverse ++ sample :: remaining.filter test,
            clear.reverse ++ remaining.filter (fun sample => !test sample))
        rewrite [partition_samples test remaining (sample :: selected) clear, Reverse.reverse_cons, List.append_assoc]
        rfl

/-- Split the same observation into covered and clear samples with one test per original leaf.

The supplied coordinate image sends every original leaf box into the cover's
coordinate space. Each branch retains its original order, tags and weights.
-/
def Observation.partitionCover {box : Box} {mesh : Mesh box} {source : Canonical → Rational}
    (observation : Observation mesh source) (image : Box → Box) (cover : List Box) :
    List (Sample source) × List (Sample source) :=
  observation.samples.partition fun sample => meetsCover (image sample.box) cover

/-- The partition's two original lists are precisely the cover filter and its complement. -/
theorem Observation.partitionCover_original {box : Box} {mesh : Mesh box} {source : Canonical → Rational}
    (observation : Observation mesh source) (image : Box → Box) (cover : List Box) :
    let test := fun sample : Sample source => meetsCover (image sample.box) cover
    observation.partitionCover image cover =
      (observation.samples.filter test, observation.samples.filter (fun sample => !test sample)) :=
  partition_samples (fun sample => meetsCover (image sample.box) cover) observation.samples [] []

/-- The two original Boolean branches retain the complete weighted sample sum. -/
private theorem filter_weighted_sum {source : Canonical → Rational}
    (test : Sample source → Bool) (samples : List (Sample source)) :
    ((samples.filter test).map Sample.weighted).sum +
      ((samples.filter (fun sample => !test sample)).map Sample.weighted).sum =
      (samples.map Sample.weighted).sum := by
  induction samples with
  | nil =>
      change (0 : Rational) + 0 = 0
      exact (by decide : (0 : Rational) + 0 = 0)
  | cons sample tail ih =>
      rewrite [Filter.filter_cons, Filter.filter_cons]
      let selected := ((tail.filter test).map Sample.weighted).sum
      let clear := ((tail.filter (fun sample => !test sample)).map Sample.weighted).sum
      let total := (tail.map Sample.weighted).sum
      let value := sample.weighted
      cases test sample
      · change selected + (value + clear) = value + total
        exact (by ring1 : selected + (value + clear) = value + (selected + clear)).trans
          (congrArg (fun part : Rational => value + part) ih)
      · change (value + selected) + clear = value + total
        exact (by ring1 : (value + selected) + clear = value + (selected + clear)).trans
          (congrArg (fun part : Rational => value + part) ih)

/-- The retained cover-selected and clear words add to the original observation total. -/
theorem Observation.partitionCover_total {box : Box} {mesh : Mesh box} {source : Canonical → Rational}
    (observation : Observation mesh source) (image : Box → Box) (cover : List Box) :
    let partition := observation.partitionCover image cover
    (partition.1.map Sample.weighted).sum + (partition.2.map Sample.weighted).sum = observation.total := by
  dsimp only
  rewrite [observation.partitionCover_original]
  exact (filter_weighted_sum (fun sample => meetsCover (image sample.box) cover) observation.samples).trans
    observation.total_eq.symm

/-- A box meeting a cover box fits in its coordinate enlargement when both widths are bounded.

The overlap point is computed from the original endpoints. The conclusion
includes point boxes and contact along a shared edge.
-/
theorem refines_enlarge_of_not_separated {leaf cover : Box} {margin : Rational}
    (marginNonnegative : 0 ≤ margin) (widthX : leaf.widthX ≤ margin)
    (widthY : leaf.widthY ≤ margin) (overlap : ¬leaf.Separated cover) :
    leaf.Refines (cover.enlarge margin marginNonnegative) := by
  have common := Box.contains_overlapPoint_of_not_separated overlap
  obtain ⟨inLeaf, inCover⟩ := common
  constructor
  · calc
      cover.xLower - margin ≤ (Box.overlapPoint leaf cover).re - leaf.widthX :=
        Arithmetic.sub_le_sub_direct inCover.1 widthX
      _ ≤ leaf.xUpper - leaf.widthX :=
        Arithmetic.sub_le_sub_direct inLeaf.2.1 (le_refl _)
      _ = leaf.xLower := by dsimp only [Box.widthX]; ring1
  constructor
  · calc
      leaf.xUpper = leaf.xLower + leaf.widthX := by dsimp only [Box.widthX]; ring1
      _ ≤ (Box.overlapPoint leaf cover).re + margin :=
        Arithmetic.add_le_add_direct inLeaf.1 widthX
      _ ≤ cover.xUpper + margin :=
        Arithmetic.add_le_add_direct inCover.2.1 (le_refl _)
  constructor
  · calc
      cover.yLower - margin ≤ (Box.overlapPoint leaf cover).im - leaf.widthY :=
        Arithmetic.sub_le_sub_direct inCover.2.2.1 widthY
      _ ≤ leaf.yUpper - leaf.widthY :=
        Arithmetic.sub_le_sub_direct inLeaf.2.2.2 (le_refl _)
      _ = leaf.yLower := by dsimp only [Box.widthY]; ring1
  · calc
      leaf.yUpper = leaf.yLower + leaf.widthY := by dsimp only [Box.widthY]; ring1
      _ ≤ (Box.overlapPoint leaf cover).im + margin :=
        Arithmetic.add_le_add_direct inLeaf.2.2.1 widthY
      _ ≤ cover.yUpper + margin :=
        Arithmetic.add_le_add_direct inCover.2.2.2 (le_refl _)

/-- A squared-diagonal bound gives the same enlargement for an intersecting box. -/
theorem refines_enlarge_of_diagonal {leaf cover : Box} {margin : Rational}
    (nonnegative : 0 ≤ margin) (diagonal : leaf.diagonalSq ≤ margin ^ 2)
    (overlap : ¬leaf.Separated cover) :
    leaf.Refines (cover.enlarge margin nonnegative) := by
  have widths := Box.Bounds.Diameter.widths_le_of_diagonal nonnegative diagonal
  exact refines_enlarge_of_not_separated nonnegative widths.1 widths.2 overlap

/-- One intersecting leaf has at most the content of the enlarged cover box. -/
theorem content_le_enlarge_of_diagonal {leaf cover : Box} {margin : Rational}
    (nonnegative : 0 ≤ margin) (diagonal : leaf.diagonalSq ≤ margin ^ 2)
    (overlap : ¬leaf.Separated cover) :
    Box.Content.boxContent leaf ≤ Box.Content.boxContent (cover.enlarge margin nonnegative) :=
  Box.Content.boxContent_le_of_refines (refines_enlarge_of_diagonal nonnegative diagonal overlap)

/-- Sum the original contents of the leaves selected by a box test in cut-tree order. -/
@[expose] def selectedContent {box : Box} (mesh : Mesh box) (test : Box → Bool) : Rational :=
  match mesh with
  | .leaf _ => if test box then Box.Content.boxContent box else 0
  | .vertical _ _ left right => left.selectedContent test + right.selectedContent test
  | .horizontal _ _ lower upper => lower.selectedContent test + upper.selectedContent test

/-- Every selected original leaf refines the same target box. -/
@[expose] def SelectedInside {box : Box} (mesh : Mesh box) (test : Box → Bool) (target : Box) : Prop :=
  match mesh with
  | .leaf _ => test box = true → box.Refines target
  | .vertical _ _ left right => left.SelectedInside test target ∧ right.SelectedInside test target
  | .horizontal _ _ lower upper => lower.SelectedInside test target ∧ upper.SelectedInside test target

/-- Transfer selected-leaf containment using each leaf's refinement of the original tree root. -/
theorem SelectedInside.transfer {box target next : Box} (mesh : Mesh box) (test : Box → Bool)
    (inside : mesh.SelectedInside test target)
    (transfer : ∀ leaf : Box, leaf.Refines box → leaf.Refines target → leaf.Refines next) :
    mesh.SelectedInside test next := by
  induction mesh with
  | leaf tag =>
      intro selected
      exact transfer _ (Box.refines_refl _) (inside selected)
  | @vertical parent cut valid left right leftIH rightIH =>
      exact ⟨leftIH inside.1 (fun leaf root targetInside =>
        transfer leaf (root.trans (parent.verticalLeft_refines cut valid)) targetInside),
        rightIH inside.2 (fun leaf root targetInside =>
        transfer leaf (root.trans (parent.verticalRight_refines cut valid)) targetInside)⟩
  | @horizontal parent cut valid lower upper lowerIH upperIH =>
      exact ⟨lowerIH inside.1 (fun leaf root targetInside =>
        transfer leaf (root.trans (parent.horizontalLower_refines cut valid)) targetInside),
        upperIH inside.2 (fun leaf root targetInside =>
        transfer leaf (root.trans (parent.horizontalUpper_refines cut valid)) targetInside)⟩

/-- Clip a rational coordinate to the closed ordered interval. -/
@[expose] def clip (lower upper value : Rational) : Rational := min (max value lower) upper

/-- The clipped coordinate remains inside its original ordered interval. -/
theorem clip_inside {lower upper : Rational} (ordered : lower ≤ upper) (value : Rational) :
    lower ≤ clip lower upper value ∧ clip lower upper value ≤ upper :=
  ⟨Basic.le_min (Basic.le_max_right value lower) ordered, Basic.min_le_right _ _⟩

/-- A selected leaf lies below the clipped cut when it lies below both original bounds. -/
theorem le_clip {lower upper value leafUpper : Rational}
    (beforeCut : leafUpper ≤ value) (beforeUpper : leafUpper ≤ upper) :
    leafUpper ≤ clip lower upper value :=
  Basic.le_min (beforeCut.trans (Basic.le_max_left value lower)) beforeUpper

/-- A selected leaf lies above the clipped cut when it lies above both original bounds. -/
theorem clip_le {lower upper value leafLower : Rational}
    (afterCut : value ≤ leafLower) (afterLower : lower ≤ leafLower) :
    clip lower upper value ≤ leafLower :=
  (Basic.min_le_left _ _).trans (Basic.max_le afterCut afterLower)

/-- Selected leaves contained in one target have combined original content at most its content.

At each original cut, the cut coordinate is clipped to the target. The two
target children retain all selected leaves of the corresponding original
subtrees, and their contents add exactly, including collapsed children.
-/
theorem selectedContent_le {box : Box} (mesh : Mesh box) (test : Box → Bool)
    (target : Box) (inside : mesh.SelectedInside test target) :
    mesh.selectedContent test ≤ Box.Content.boxContent target := by
  induction mesh generalizing target with
  | @leaf leafBox tag =>
      by_cases chosen : test leafBox = true
      · have refined := inside chosen
        change (if test leafBox then Box.Content.boxContent leafBox else 0) ≤ _
        rw [chosen]
        exact Box.Content.boxContent_le_of_refines refined
      · change (if test leafBox then Box.Content.boxContent leafBox else 0) ≤ _
        have no : test leafBox = false := Bool.eq_false_iff.mpr chosen
        rw [no]
        exact Box.Content.boxContent_nonneg _
  | @vertical parent cut valid left right leftIH rightIH =>
      let coordinate := clip target.xLower target.xUpper cut
      have validTarget : target.xLower ≤ coordinate ∧ coordinate ≤ target.xUpper :=
        clip_inside target.x_valid cut
      let targetLeft := target.verticalLeft coordinate validTarget
      let targetRight := target.verticalRight coordinate validTarget
      have leftInside : left.SelectedInside test targetLeft :=
        SelectedInside.transfer left test inside.1 (fun _ root contained =>
          ⟨contained.1, le_clip root.2.1 contained.2.1, contained.2.2.1, contained.2.2.2⟩)
      have rightInside : right.SelectedInside test targetRight :=
        SelectedInside.transfer right test inside.2 (fun _ root contained =>
          ⟨clip_le root.1 contained.1, contained.2.1, contained.2.2.1, contained.2.2.2⟩)
      change left.selectedContent test + right.selectedContent test ≤ _
      calc
        _ ≤ Box.Content.boxContent targetLeft + Box.Content.boxContent targetRight :=
          Arithmetic.add_le_add_direct (leftIH targetLeft leftInside) (rightIH targetRight rightInside)
        _ = _ := Box.Content.vertical_content_add target coordinate validTarget
  | @horizontal parent cut valid lower upper lowerIH upperIH =>
      let coordinate := clip target.yLower target.yUpper cut
      have validTarget : target.yLower ≤ coordinate ∧ coordinate ≤ target.yUpper :=
        clip_inside target.y_valid cut
      let targetLower := target.horizontalLower coordinate validTarget
      let targetUpper := target.horizontalUpper coordinate validTarget
      have lowerInside : lower.SelectedInside test targetLower :=
        SelectedInside.transfer lower test inside.1 (fun _ root contained =>
          ⟨contained.1, contained.2.1, contained.2.2.1, le_clip root.2.2.2 contained.2.2.2⟩)
      have upperInside : upper.SelectedInside test targetUpper :=
        SelectedInside.transfer upper test inside.2 (fun _ root contained =>
          ⟨contained.1, contained.2.1, clip_le root.2.2.1 contained.2.2.1, contained.2.2.2⟩)
      change lower.selectedContent test + upper.selectedContent test ≤ _
      calc
        _ ≤ Box.Content.boxContent targetLower + Box.Content.boxContent targetUpper :=
          Arithmetic.add_le_add_direct (lowerIH targetLower lowerInside) (upperIH targetUpper upperInside)
        _ = _ := Box.Content.horizontal_content_add target coordinate validTarget

/-- A fine mesh selects only leaves contained in one enlarged intersected box. -/
theorem selectedInside_single {box : Box} (mesh : Mesh box) (cover : Box) {margin : Rational}
    (nonnegative : 0 ≤ margin) (fine : mesh.Fine (margin ^ 2)) :
    mesh.SelectedInside (fun leaf => meetsCover leaf [cover]) (cover.enlarge margin nonnegative) := by
  induction mesh with
  | @leaf leafBox tag =>
      intro selected
      change meetsCover leafBox [cover] = true at selected
      have overlap : ¬leafBox.Separated cover := by
        intro separated
        have decision : decide (leafBox.Separated cover) = true := decide_eq_true separated
        change (!(decide (leafBox.Separated cover)) || false) = true at selected
        rw [decision] at selected
        nomatch selected
      exact refines_enlarge_of_diagonal nonnegative fine overlap
  | vertical _ _ _ _ leftIH rightIH => exact ⟨leftIH fine.1, rightIH fine.2⟩
  | horizontal _ _ _ _ lowerIH upperIH => exact ⟨lowerIH fine.1, upperIH fine.2⟩

/-- The selected original mesh contents are paid by a single enlarged cover box. -/
theorem selectedContent_single_le {box : Box} (mesh : Mesh box) (cover : Box) {margin : Rational}
    (nonnegative : 0 ≤ margin) (fine : mesh.Fine (margin ^ 2)) :
    mesh.selectedContent (fun leaf => meetsCover leaf [cover]) ≤
      Box.Content.boxContent (cover.enlarge margin nonnegative) :=
  mesh.selectedContent_le _ _ (mesh.selectedInside_single cover nonnegative fine)

/-- The recursive selected content is the sum of the same retained observation weights. -/
theorem selectedContent_samples {box : Box} (mesh : Mesh box) (source : Canonical → Rational)
    (test : Box → Bool) :
    (((mesh.samples source).filter fun sample => test sample.box).map Sample.weight).sum =
      mesh.selectedContent test := by
  induction mesh with
  | @leaf leafBox tag =>
      let sample : Sample source := ⟨leafBox, tag, Box.Content.boxContent leafBox, rfl, source tag.point, rfl⟩
      change (([sample].filter fun entry => test entry.box).map Sample.weight).sum = _
      cases selected : test leafBox with
      | false =>
          have rejected : ¬(fun entry : Sample source => test entry.box) sample = true := by
            change ¬test leafBox = true
            rw [selected]
            intro impossible
            nomatch impossible
          rw [Purelib.Data.List.Filter.filter_cons_of_neg
            (predicate := fun entry : Sample source => test entry.box) (head := sample) (tail := []) rejected]
          change 0 = if test leafBox then _ else 0
          rw [selected]
          rfl
      | true =>
          have accepted : (fun entry : Sample source => test entry.box) sample = true := selected
          rw [Purelib.Data.List.Filter.filter_cons_of_pos
            (predicate := fun entry : Sample source => test entry.box) (head := sample) (tail := []) accepted]
          change Box.Content.boxContent leafBox + 0 = if test leafBox then _ else 0
          rw [selected]
          exact (Field.add_comm _ _).trans (Field.zero_add _)
  | vertical _ _ left right leftIH rightIH =>
      change ((((left.samples source ++ right.samples source).filter _).map Sample.weight).sum) = _
      rw [Purelib.Data.List.Filter.filter_append, Purelib.Data.List.Map.map_append,
        Purelib.Data.List.Fold.sum_append Field.zero_add Field.add_assoc, leftIH, rightIH]
      rfl
  | horizontal _ _ lower upper lowerIH upperIH =>
      change ((((lower.samples source ++ upper.samples source).filter _).map Sample.weight).sum) = _
      rw [Purelib.Data.List.Filter.filter_append, Purelib.Data.List.Map.map_append,
        Purelib.Data.List.Fold.sum_append Field.zero_add Field.add_assoc, lowerIH, upperIH]
      rfl

/-- The original observation's boundary-affected weights are paid by one enlarged cover box. -/
theorem Observation.boundarySamples_single_le {box : Box} {mesh : Mesh box}
    {source : Canonical → Rational} (observation : Observation mesh source)
    (cover : Box) {margin : Rational} (nonnegative : 0 ≤ margin) (fine : mesh.Fine (margin ^ 2)) :
    ((observation.boundarySamples [cover]).map Sample.weight).sum ≤
      Box.Content.boxContent (cover.enlarge margin nonnegative) := by
  change ((observation.samples.filter fun sample => meetsCover sample.box [cover]).map Sample.weight).sum ≤ _
  rw [observation.samples_eq, selectedContent_samples mesh source (fun leaf => meetsCover leaf [cover])]
  exact mesh.selectedContent_single_le cover nonnegative fine

/-- Pointwise equal tests produce the same sum of original selected contents. -/
theorem selectedContent_congr {box : Box} (mesh : Mesh box) (first second : Box → Bool)
    (equal : ∀ leaf, first leaf = second leaf) :
    mesh.selectedContent first = mesh.selectedContent second := by
  induction mesh with
  | @leaf leafBox tag =>
      change (if first leafBox then Box.Content.boxContent leafBox else 0) =
        (if second leafBox then Box.Content.boxContent leafBox else 0)
      rw [equal leafBox]
  | vertical _ _ _ _ leftIH rightIH =>
      change _ + _ = _ + _
      rw [leftIH, rightIH]
  | horizontal _ _ _ _ lowerIH upperIH =>
      change _ + _ = _ + _
      rw [lowerIH, upperIH]

/-- A test refining another test selects no more of the original mesh's content.

The implication is checked on the original leaf boxes. Each retained leaf is
counted once, including repeated geometric boxes at distinct occurrences. -/
theorem selectedContent_mono {box : Box} (mesh : Mesh box) (first second : Box → Bool)
    (included : ∀ leaf, first leaf = true → second leaf = true) :
    mesh.selectedContent first ≤ mesh.selectedContent second := by
  induction mesh with
  | @leaf leafBox tag =>
      change (if first leafBox then Box.Content.boxContent leafBox else 0) ≤
        (if second leafBox then Box.Content.boxContent leafBox else 0)
      cases firstValue : first leafBox with
      | false =>
          cases secondValue : second leafBox with
          | false => exact le_refl _
          | true => exact Box.Content.boxContent_nonneg _
      | true =>
          have secondValue := included leafBox firstValue
          rw [secondValue]
  | vertical _ _ left right leftIH rightIH =>
      exact Arithmetic.add_le_add_direct leftIH rightIH
  | horizontal _ _ lower upper lowerIH upperIH =>
      exact Arithmetic.add_le_add_direct lowerIH upperIH

/-- The union of two tests counts each original leaf once and costs at most both separate sums. -/
theorem selectedContent_union_le {box : Box} (mesh : Mesh box) (first second : Box → Bool) :
    mesh.selectedContent (fun leaf => first leaf || second leaf) ≤
      mesh.selectedContent first + mesh.selectedContent second := by
  induction mesh with
  | @leaf leafBox tag =>
      change (if first leafBox || second leafBox then Box.Content.boxContent leafBox else 0) ≤
        (if first leafBox then Box.Content.boxContent leafBox else 0) +
          (if second leafBox then Box.Content.boxContent leafBox else 0)
      cases firstValue : first leafBox with
      | false =>
          cases secondValue : second leafBox with
          | false =>
              change (0 : Rational) ≤ 0 + 0
              rw [Field.zero_add]
          | true =>
              change Box.Content.boxContent leafBox ≤ 0 + Box.Content.boxContent leafBox
              rw [Field.zero_add]
      | true =>
          cases secondValue : second leafBox with
          | false =>
              change Box.Content.boxContent leafBox ≤ Box.Content.boxContent leafBox + 0
              rw [Field.add_comm, Field.zero_add]
          | true =>
              change Box.Content.boxContent leafBox ≤
                Box.Content.boxContent leafBox + Box.Content.boxContent leafBox
              exact le_add_of_nonneg_right (Box.Content.boxContent_nonneg _)
  | vertical _ _ left right leftIH rightIH =>
      change left.selectedContent _ + right.selectedContent _ ≤
        (left.selectedContent first + right.selectedContent first) +
          (left.selectedContent second + right.selectedContent second)
      calc
        _ ≤ (left.selectedContent first + left.selectedContent second) +
            (right.selectedContent first + right.selectedContent second) :=
          Arithmetic.add_le_add_direct leftIH rightIH
        _ = _ := by ring1
  | horizontal _ _ lower upper lowerIH upperIH =>
      change lower.selectedContent _ + upper.selectedContent _ ≤
        (lower.selectedContent first + upper.selectedContent first) +
          (lower.selectedContent second + upper.selectedContent second)
      calc
        _ ≤ (lower.selectedContent first + lower.selectedContent second) +
            (upper.selectedContent first + upper.selectedContent second) :=
          Arithmetic.add_le_add_direct lowerIH upperIH
        _ = _ := by ring1

/-- Splitting a finite cover into its head and tail bounds the once-selected content by both parts. -/
theorem selectedContent_cover_cons_le {box : Box} (mesh : Mesh box) (cover : Box) (tail : List Box) :
    mesh.selectedContent (fun leaf => meetsCover leaf (cover :: tail)) ≤
      mesh.selectedContent (fun leaf => meetsCover leaf [cover]) +
        mesh.selectedContent (fun leaf => meetsCover leaf tail) := by
  have equal : ∀ leaf, meetsCover leaf (cover :: tail) =
      (meetsCover leaf [cover] || meetsCover leaf tail) := by
    intro leaf
    change (!(decide (leaf.Separated cover)) || meetsCover leaf tail) =
      ((!(decide (leaf.Separated cover)) || false) || meetsCover leaf tail)
    cases decide (leaf.Separated cover) <;> rfl
  rw [mesh.selectedContent_congr _ _ equal]
  exact mesh.selectedContent_union_le _ _

/-- A fine mesh's once-selected leaf content is paid by the ordered enlarged cover boxes. -/
theorem selectedContent_cover_le {box : Box} (mesh : Mesh box) (cover : List Box) {margin : Rational}
    (nonnegative : 0 ≤ margin) (fine : mesh.Fine (margin ^ 2)) :
    mesh.selectedContent (fun leaf => meetsCover leaf cover) ≤
      (cover.map fun candidate => Box.Content.boxContent (candidate.enlarge margin nonnegative)).sum := by
  induction cover with
  | nil =>
      have empty : mesh.selectedContent (fun leaf => meetsCover leaf []) = 0 := by
        induction mesh with
        | leaf tag => rfl
        | vertical _ _ left right leftIH rightIH =>
            change left.selectedContent _ + right.selectedContent _ = 0
            rw [leftIH fine.1, rightIH fine.2, Field.zero_add]
        | horizontal _ _ lower upper lowerIH upperIH =>
            change lower.selectedContent _ + upper.selectedContent _ = 0
            rw [lowerIH fine.1, upperIH fine.2, Field.zero_add]
      rw [empty]
      exact le_refl _
  | cons head tail tailIH =>
      calc
        _ ≤ mesh.selectedContent (fun leaf => meetsCover leaf [head]) +
            mesh.selectedContent (fun leaf => meetsCover leaf tail) :=
          mesh.selectedContent_cover_cons_le head tail
        _ ≤ Box.Content.boxContent (head.enlarge margin nonnegative) +
            (tail.map fun candidate => Box.Content.boxContent (candidate.enlarge margin nonnegative)).sum :=
          Arithmetic.add_le_add_direct (mesh.selectedContent_single_le head nonnegative fine) tailIH
        _ = _ := rfl

/-- The actual retained boundary samples are paid by the enlarged ordered finite cover.

The original observation is filtered once, so overlapping cover boxes never
duplicate a leaf on the left. Each cover occurrence contributes its own
enlarged content on the right, including collapsed original boxes.
-/
theorem Observation.boundarySamples_cover_le {box : Box} {mesh : Mesh box}
    {source : Canonical → Rational} (observation : Observation mesh source)
    (cover : List Box) {margin : Rational} (nonnegative : 0 ≤ margin) (fine : mesh.Fine (margin ^ 2)) :
    ((observation.boundarySamples cover).map Sample.weight).sum ≤
      (cover.map fun candidate => Box.Content.boxContent (candidate.enlarge margin nonnegative)).sum := by
  change ((observation.samples.filter fun sample => meetsCover sample.box cover).map Sample.weight).sum ≤ _
  rw [observation.samples_eq, selectedContent_samples mesh source (fun leaf => meetsCover leaf cover)]
  exact mesh.selectedContent_cover_le cover nonnegative fine

/-- The linear enlargement coefficient from the original boxes and their finite occurrence count. -/
@[expose] def coverEnlargementWeight (cover : List Box) : Rational :=
  (cover.map fun candidate => 2 * (candidate.widthX + candidate.widthY) + 4).sum

/-- Every original ordered box contributes a nonnegative enlargement coefficient. -/
theorem coverEnlargementWeight_nonneg (cover : List Box) : 0 ≤ coverEnlargementWeight cover := by
  induction cover with
  | nil => exact le_refl _
  | cons head tail tailIH =>
      change 0 ≤ (2 * (head.widthX + head.widthY) + 4) + coverEnlargementWeight tail
      have widths := Arithmetic.add_le_add_direct head.widthX_nonneg head.widthY_nonneg
      have scaled := Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) widths
      have coefficient := Arithmetic.add_le_add_direct scaled (by decide : (0 : Rational) ≤ 4)
      exact Arithmetic.add_le_add_direct coefficient tailIH

/-- An explicit positive coordinate margin for the original ordered boxes and a positive extra-content budget. -/
@[expose] def coverMargin (cover : List Box) (extra : Rational) : Rational :=
  min 1 (Purelib.Approximation.Rational.Budget.Weighted.allowance extra (coverEnlargementWeight cover))

/-- A positive extra-content request yields a positive margin, including for an empty cover. -/
theorem coverMargin_positive (cover : List Box) {extra : Rational} (positive : 0 < extra) :
    0 < coverMargin cover extra :=
  Basic.lt_min (by decide) (Purelib.Approximation.Rational.Budget.Weighted.allowance_positive
    positive (coverEnlargementWeight_nonneg cover))

/-- The selected margin is at most one and its weighted enlargement is paid by the request. -/
theorem coverMargin_payment (cover : List Box) {extra : Rational} (positive : 0 < extra) :
    coverMargin cover extra ≤ 1 ∧ coverEnlargementWeight cover * coverMargin cover extra ≤ extra := by
  have weightNonnegative := coverEnlargementWeight_nonneg cover
  constructor
  · exact Basic.min_le_left _ _
  · calc
      _ ≤ coverEnlargementWeight cover *
          Purelib.Approximation.Rational.Budget.Weighted.allowance extra (coverEnlargementWeight cover) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.min_le_right _ _) weightNonnegative
      _ ≤ extra := Purelib.Approximation.Rational.Budget.Weighted.mul_allowance_le positive.le weightNonnegative

/-- An enlarged box has its original content plus the exact coordinate-margin terms. -/
theorem enlarge_content (box : Box) (margin : Rational) (nonnegative : 0 ≤ margin) :
    Box.Content.boxContent (box.enlarge margin nonnegative) =
      Box.Content.boxContent box + (2 * (box.widthX + box.widthY) * margin + 4 * margin ^ 2) := by
  dsimp only [Box.Content.boxContent, Box.widthX, Box.widthY, Box.enlarge]
  ring1

/-- The enlargement of an ordered finite cover costs its original content plus a linear margin charge. -/
theorem enlargedCover_content_le (cover : List Box) (margin : Rational)
    (nonnegative : 0 ≤ margin) (small : margin ≤ 1) :
    (cover.map fun candidate => Box.Content.boxContent (candidate.enlarge margin nonnegative)).sum ≤
      (cover.map Box.Content.boxContent).sum + coverEnlargementWeight cover * margin := by
  have squareBound : margin ^ 2 ≤ margin := by
    have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct small nonnegative
    calc
      margin ^ 2 = margin * margin := by ring1
      _ ≤ margin * 1 := scaled
      _ = margin := by ring1
  induction cover with
  | nil =>
      change (0 : Rational) ≤ 0 + 0 * margin
      have zero : (0 : Rational) + 0 * margin = 0 := by ring1
      rw [zero]
  | cons head tail tailIH =>
      change Box.Content.boxContent (head.enlarge margin nonnegative) +
          (tail.map fun candidate => Box.Content.boxContent (candidate.enlarge margin nonnegative)).sum ≤
        (Box.Content.boxContent head + (tail.map Box.Content.boxContent).sum) +
          ((2 * (head.widthX + head.widthY) + 4) + coverEnlargementWeight tail) * margin
      have first : Box.Content.boxContent (head.enlarge margin nonnegative) ≤
          Box.Content.boxContent head + (2 * (head.widthX + head.widthY) + 4) * margin := by
        rw [enlarge_content]
        have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct squareBound (by decide : (0 : Rational) ≤ 4)
        calc
          _ ≤ Box.Content.boxContent head + (2 * (head.widthX + head.widthY) * margin + 4 * margin) :=
            Arithmetic.add_le_add_direct (le_refl _) (Arithmetic.add_le_add_direct (le_refl _) scaled)
          _ = _ := by ring1
      calc
        _ ≤ (Box.Content.boxContent head + (2 * (head.widthX + head.widthY) + 4) * margin) +
            ((tail.map Box.Content.boxContent).sum + coverEnlargementWeight tail * margin) :=
          Arithmetic.add_le_add_direct first tailIH
        _ = _ := by ring1

/-- The selected positive margin pays the enlarged cover from its original content and the extra budget. -/
theorem coverMargin_enlarged_content_le (cover : List Box) {extra : Rational} (positive : 0 < extra) :
    (cover.map fun candidate => Box.Content.boxContent
      (candidate.enlarge (coverMargin cover extra) (coverMargin_positive cover positive).le)).sum ≤
      (cover.map Box.Content.boxContent).sum + extra := by
  have payment := coverMargin_payment cover positive
  exact (enlargedCover_content_le cover _ (coverMargin_positive cover positive).le payment.1).trans
    (Arithmetic.add_le_add_direct (le_refl _) payment.2)

/-- Construct the original midpoint cut mesh for the margin selected from the actual cover. -/
@[expose] def coverMesh (box : Box) (cover : List Box) (extra : Rational) : Mesh box :=
  forTolerance box (coverMargin cover extra ^ 2)

/-- The constructed cover mesh has the same selected squared-diagonal bound. -/
theorem coverMesh_fine (box : Box) (cover : List Box) {extra : Rational} (positive : 0 < extra) :
    (coverMesh box cover extra).Fine (coverMargin cover extra ^ 2) :=
  forTolerance_fine box _ (Arithmetic.pow_pos_direct (coverMargin_positive cover positive) 2)

/-- The actual constructed mesh observation costs at most the original cover content plus the extra budget.

The same original cover computes the positive margin, selects the genuine
cut tree, and filters that tree's cached observation. No external leaf
membership, weighted sum or enlarged-content payment is assumed.
-/
theorem coverMesh_observation_le (box : Box) (cover : List Box) {extra : Rational} (positive : 0 < extra)
    (source : Canonical → Rational) :
    ((((coverMesh box cover extra).observe source).boundarySamples cover).map Sample.weight).sum ≤
      (cover.map Box.Content.boxContent).sum + extra := by
  have selected := ((coverMesh box cover extra).observe source).boundarySamples_cover_le cover
    (coverMargin_positive cover positive).le (coverMesh_fine box cover positive)
  exact selected.trans (coverMargin_enlarged_content_le cover positive)

open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Polynomial.Dense.Rational.Sign.Interval.Basic (Certificate)

/-- A successful original curve cover constructs a fine mesh whose affected observation is paid by the total request.

The original successful cover uses half the positive request. Its exact
ordered boxes choose the positive mesh margin for the other half, and the
same boxes filter the constructed mesh's retained observation.
-/
theorem curvePaid_observation_le {curve : RationalCurve} {start stop : Rational}
    {prepared : Prepared curve start stop} {outer : RationalMap}
    (image : prepared.Composition outer) (interval : Bounds) (attempts : Box.Boundary.Curve.Attempts image interval)
    (first : Certificate attempts.1.denominator.val interval)
    (second : Certificate attempts.2.denominator.val interval)
    (scale : Rational) (positive : 0 < scale)
    (paid : Box.Boundary.Curve.Paid image interval attempts first second (scale / 2))
    (box : Box) (source : Canonical → Rational) :
    let cover := paid.boxes
    let mesh := coverMesh box cover (scale / 2)
    ((mesh.observe source).boundarySamples cover |>.map Sample.weight).sum ≤ scale := by
  let cover := paid.boxes
  have halfPositive : 0 < scale / 2 := Field.div_pos_direct positive (by decide)
  have halfSum : scale / 2 + scale / 2 = scale := by
    calc
      _ = (scale / 2) * 2 := by ring1
      _ = scale := Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)
  have selected := coverMesh_observation_le box cover halfPositive source
  have covered : (cover.map Box.Content.boxContent).sum ≤ scale / 2 := paid.paid
  exact selected.trans ((Arithmetic.add_le_add_direct covered (le_refl _)).trans_eq halfSum)

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

end
