module

public import Purelib.Geometry.Surfaces.Atlas.BoxImage.Reading
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Mask.Signed
public import Purelib.Geometry.Surfaces.Atlas.Partition
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Boundary.Signed
import Purelib.Data.List.Filter
import Purelib.Data.List.Membership
import Purelib.Data.List.Nodup

/-! # Physical sample multiplicity of a finite chart partition -/

public section

namespace Purelib.Geometry.Surfaces.Atlas.Chart

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Polygons.SignedArea.CoordinateFan (coordinate)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)

variable {Ambient Cell : Type} {faceCount : Nat}
  {position : Fin faceCount → Point Rational → Ambient} {regions : Fin faceCount → Ambient → Prop}
  {faceOf : Cell → Fin faceCount} {boxes : Cell → Box} {maps : Cell → RationalMap} {word : List Cell}
  {physical : Point Rational → Ambient}
  {forward inverse : Cell → RationalMap} {domains targets : Cell → Point Rational → Prop}
  {enclosures : Cell → Box}

/-- Use the original inverse test only inside the cell's physical image enclosure. -/
@[expose] def enclosedInverseMem (inverse : RationalMap) (source enclosure : Box) (tag : Canonical) : Prop :=
  enclosure.Contains tag ∧ inverse.Defined (coordinatePoint tag) ∧ inverseMem inverse.eval source tag

/-- Decide the enclosing box before applying the original inverse at the same tag. -/
instance enclosedInverseMemDecidable (inverse : RationalMap) (source enclosure : Box) (tag : Canonical) :
    Decidable (enclosedInverseMem inverse source enclosure tag) := by
  match (inferInstance : Decidable (enclosure.Contains tag)) with
  | .isFalse outside => exact .isFalse (fun member => outside member.1)
  | .isTrue inside =>
    match readTag inverse source tag with
    | .invalid undefined => exact .isFalse (fun member => undefined member.2.1)
    | .read reading =>
      match reading.member with
      | .isFalse outside => exact .isFalse (fun member => outside (reading.member_iff.mpr member.2.2))
      | .isTrue member => exact .isTrue ⟨inside, reading.defined, reading.member_iff.mp member⟩

/-- An admitted target tag preserves the original inverse test under enclosure. -/
theorem enclosedInverseMem_iff {inverse : RationalMap} {source enclosure : Box} {tag : Canonical}
    (inside : enclosure.Contains tag) (valid : inverse.Defined (coordinatePoint tag)) :
    enclosedInverseMem inverse source enclosure tag ↔ inverseMem inverse.eval source tag :=
  ⟨fun member => member.2.2, fun member => ⟨inside, valid, member⟩⟩

/-- The common-mesh guard retains the exact original masked reading on an admitted cell mesh.

The guard leaves every original accepted sample in its original position
with its cached physical density and content. The target proof applies to
the original root and hence to all the saved leaf tags.
-/
theorem enclosedObservation_total {root : Box} {mesh : Mesh root} {density : Canonical → Rational}
    (original : Mesh.Observation mesh density) (inverse : RationalMap) (source enclosure : Box)
    (admitted : ∀ tag, root.Contains tag → enclosure.Contains tag ∧ inverse.Defined (coordinatePoint tag)) :
    (original.mask (enclosedInverseMem inverse source enclosure)).total =
      (imageObservation original inverse source).total := by
  rw [original.mask_total, imageObservation_total]
  let guarded (sample : Mesh.Sample density) := decide (enclosedInverseMem inverse source enclosure sample.tag.point)
  let originalTest (sample : Mesh.Sample density) := decide (inverseMem inverse.eval source sample.tag.point)
  have test_eq (sample : Mesh.Sample density) (member : sample ∈ original.samples) :
      guarded sample = originalTest sample := by
    have stored : sample ∈ mesh.samples density :=
      original.samples_eq ▸ member
    have allowed := admitted sample.tag.point (mesh.samples_tag_inside density sample stored)
    have equivalent := enclosedInverseMem_iff (source := source) allowed.1 allowed.2
    change decide (enclosedInverseMem inverse source enclosure sample.tag.point) =
      decide (inverseMem inverse.eval source sample.tag.point)
    by_cases accepted : inverseMem inverse.eval source sample.tag.point
    · rw [decide_eq_true (equivalent.mpr accepted), decide_eq_true accepted]
    · rw [decide_eq_false (fun member => accepted (equivalent.mp member)), decide_eq_false accepted]
  have same : ∀ samples : List (Mesh.Sample density), (∀ sample ∈ samples, guarded sample = originalTest sample) →
      samples.filter guarded = samples.filter originalTest := by
    intro samples
    induction samples with
    | nil => intro _; rfl
    | cons head tail ih =>
      intro equal
      rw [Filter.filter_cons, Filter.filter_cons, equal head (.head tail)]
      rw [ih (fun sample member => equal sample (.tail head member))]
  rw [same original.samples test_eq]

/-- Interpret a cell's original inverse test in the common physical coordinates.

The rational coordinate map represents the same bounded image as the original
atlas position. The exact inverse test and bounded parameter therefore
identify the same original cell occurrence at the physical tag.
-/
private theorem inverseMem_iff_parameter
    (physicalInjective : ∀ first last, physical first = physical last → first = last)
    (charts : ∀ cell, Chart (forward cell).eval (inverse cell).eval (domains cell) (targets cell))
    (admitted : ∀ cell ∈ word, ∀ parameter, (boxes cell).Contains (coordinate parameter) → domains cell parameter)
    (enclosed : ∀ cell ∈ word, ∀ parameter, (boxes cell).Contains (coordinate parameter) →
      (enclosures cell).Contains (coordinate ((forward cell).eval parameter)))
    (agrees : ∀ cell ∈ word, ∀ parameter, (boxes cell).Contains (coordinate parameter) →
      physical ((forward cell).eval parameter) = position (faceOf cell) ((maps cell).eval parameter))
    (tag : Canonical) (cell : Cell) (member : cell ∈ word)
    (target : (enclosures cell).Contains tag →
      targets cell (coordinatePoint tag) ∧ (inverse cell).Defined (coordinatePoint tag)) :
    enclosedInverseMem (inverse cell) (boxes cell) (enclosures cell) tag ↔
      ∃ parameter, (boxes cell).Contains (coordinate parameter) ∧
        position (faceOf cell) ((maps cell).eval parameter) = physical (coordinatePoint tag) := by
  let meaning := (charts cell).inverseMem_iff_image (boxes cell) (admitted cell member) tag
  constructor
  · rintro accepted
    obtain ⟨parameter, contains, image⟩ := (meaning (target accepted.1).1).mp accepted.2.2
    have point : (forward cell).eval parameter = coordinatePoint tag :=
      Point.ext (congrArg Canonical.re image) (congrArg Canonical.im image)
    exact ⟨parameter, contains, (agrees cell member parameter contains).symm.trans (congrArg physical point)⟩
  · rintro ⟨parameter, contains, image⟩
    have point := physicalInjective _ _ ((agrees cell member parameter contains).trans image)
    have atTag := (congrArg coordinate point).trans (coordinate_coordinatePoint tag)
    have inEnclosure := atTag ▸ enclosed cell member parameter contains
    have admittedTarget := target inEnclosure
    exact ⟨inEnclosure, admittedTarget.2, (meaning admittedTarget.1).mpr ⟨parameter, contains, atTag⟩⟩

/-- A clear physical tag has the signed count of its original atlas fiber.

Each tested bounded index is an occurrence in the original cell word.
Coverage supplies an actual original parameter, and disjointness identifies
its unique occurrence. If the tag is outside all assigned regions, the
original image-containment law excludes every inverse test.
-/
theorem imageMultiplicity_partition [DecidableEq Cell]
    (physicalInjective : ∀ first last, physical first = physical last → first = last)
    (charts : ∀ cell, Chart (forward cell).eval (inverse cell).eval (domains cell) (targets cell))
    (admitted : ∀ cell ∈ word, ∀ parameter, (boxes cell).Contains (coordinate parameter) → domains cell parameter)
    (enclosed : ∀ cell ∈ word, ∀ parameter, (boxes cell).Contains (coordinate parameter) →
      (enclosures cell).Contains (coordinate ((forward cell).eval parameter)))
    (agrees : ∀ cell ∈ word, ∀ parameter, (boxes cell).Contains (coordinate parameter) →
      physical ((forward cell).eval parameter) = position (faceOf cell) ((maps cell).eval parameter))
    (images : CellImages position regions faceOf boxes maps word)
    (coverage : CellCoverage position regions faceOf boxes maps word)
    (disjoint : CellDisjoint position faceOf boxes maps word)
    (cross : CellFacesDisjoint position faceOf boxes maps word)
    (unique : word.Nodup) (orientation : Cell → Rational)
    (positive : ∀ face ambient (saved : CellPreimage position faceOf boxes maps word face ambient),
      (boxes saved.1).StrictContains (coordinate saved.2.val) → orientation saved.1 = 1)
    (inside : Canonical → Prop) [∀ tag, Decidable (inside tag)]
    (within : ∀ tag, inside tag ↔ ∃ face, regions face (physical (coordinatePoint tag)))
    (tag : Canonical)
    (target : ∀ cell ∈ word, (enclosures cell).Contains tag →
      targets cell (coordinatePoint tag) ∧ (inverse cell).Defined (coordinatePoint tag))
    (regular : ∀ face, ¬ CellBoundary position faceOf boxes maps word face (physical (coordinatePoint tag))) :
    Mesh.signedMembership (fun index tag =>
      enclosedInverseMem (inverse (word.get index)) (boxes (word.get index)) (enclosures (word.get index)) tag)
      (fun index => orientation (word.get index)) tag = if inside tag then 1 else 0 := by
  let ambient := physical (coordinatePoint tag)
  have accepted (index : Fin word.length) := inverseMem_iff_parameter physicalInjective charts admitted enclosed agrees
    tag (word.get index) (List.getElem_mem index.isLt) (target _ (List.getElem_mem index.isLt))
  by_cases contained : inside tag
  · rw [ite_eq_left contained]
    obtain ⟨face, covered⟩ := (within tag).mp contained
    let saved := coverage face ambient covered
    obtain ⟨index, bound, same⟩ := Membership.getElem_of_mem saved.2.property.1
    let picked : Fin word.length := ⟨index, bound⟩
    have original : word.get picked = saved.1 := same
    rw [Mesh.signedMembership_single _ _ tag picked]
    · exact (congrArg orientation original).trans
        (positive face ambient saved (saved.strict_of_not_boundary (regular face)))
    · intro tested
      constructor
      · intro memberAtTag
        obtain ⟨parameter, bounded, matchesImage⟩ := (accepted tested).mp memberAtTag
        let cell := word.get tested
        have testedMember : cell ∈ word := List.getElem_mem tested.isLt
        let other : CellPreimage position faceOf boxes maps word (faceOf cell) ambient :=
          ⟨cell, parameter, testedMember, rfl, bounded, (images cell testedMember parameter bounded).1, matchesImage⟩
        have sameCell := other.same_cell_across saved disjoint cross regular
        exact Fin.ext (Nodup.getElem_index_injective unique tested.isLt picked.isLt
          (sameCell.trans original.symm))
      · intro sameIndex
        cases sameIndex
        apply (accepted picked).mpr
        let fiber := fun cell => ∃ parameter, (boxes cell).Contains (coordinate parameter) ∧
          position (faceOf cell) ((maps cell).eval parameter) = ambient
        have actual : fiber saved.1 := ⟨saved.2.val, saved.2.property.2.2.1, saved.image_eq⟩
        exact (congrArg fiber original).mpr actual
  · rw [ite_eq_right contained]
    apply Mesh.signedMembership_empty
    intro index member
    obtain ⟨parameter, bounded, image⟩ := (accepted index).mp member
    have owned := (images (word.get index) (List.getElem_mem index.isLt) parameter bounded).2
    exact contained ((within tag).mpr ⟨faceOf (word.get index), image ▸ owned⟩)

/-- Pay the common physical mesh against the signed original cellwise observations.

A clear leaf uses its actual original atlas fiber and produces the independent
region indicator. Each cell uses its own enclosing box to decide where the
original inverse must be defined. All other leaves contribute only through
the original physical cover. The bound is stated for the exact discrepancy of the saved
density values, so the original signs and weights survive the cover payment.
-/
theorem imageObservations_partition_bounds [DecidableEq Cell]
    (physicalInjective : ∀ first last, physical first = physical last → first = last)
    (charts : ∀ cell, Chart (forward cell).eval (inverse cell).eval (domains cell) (targets cell))
    (admitted : ∀ cell ∈ word, ∀ parameter, (boxes cell).Contains (coordinate parameter) → domains cell parameter)
    (enclosed : ∀ cell ∈ word, ∀ parameter, (boxes cell).Contains (coordinate parameter) →
      (enclosures cell).Contains (coordinate ((forward cell).eval parameter)))
    (agrees : ∀ cell ∈ word, ∀ parameter, (boxes cell).Contains (coordinate parameter) →
      physical ((forward cell).eval parameter) = position (faceOf cell) ((maps cell).eval parameter))
    (images : CellImages position regions faceOf boxes maps word)
    (coverage : CellCoverage position regions faceOf boxes maps word)
    (disjoint : CellDisjoint position faceOf boxes maps word)
    (cross : CellFacesDisjoint position faceOf boxes maps word)
    (unique : word.Nodup) (orientation : Cell → Rational)
    (positive : ∀ face ambient (saved : CellPreimage position faceOf boxes maps word face ambient),
      (boxes saved.1).StrictContains (coordinate saved.2.val) → orientation saved.1 = 1)
    {box : Box} {mesh : Mesh box} {density : Canonical → Rational} (original : Mesh.Observation mesh density)
    (inside : Canonical → Prop) [∀ tag, Decidable (inside tag)]
    (within : ∀ tag, inside tag ↔ ∃ face, regions face (physical (coordinatePoint tag)))
    (cover : List Box) {margin ceiling : Rational} (marginNonnegative : 0 ≤ margin)
    (ceilingNonnegative : 0 ≤ ceiling) (fine : mesh.Fine (margin ^ 2))
    (clear : ∀ sample ∈ original.samples, Mesh.meetsCover sample.box cover = false →
      (∀ cell ∈ word, (enclosures cell).Contains sample.tag.point →
        targets cell (coordinatePoint sample.tag.point) ∧ (inverse cell).Defined (coordinatePoint sample.tag.point)) ∧
      ∀ face, ¬ CellBoundary position faceOf boxes maps word face (physical (coordinatePoint sample.tag.point)))
    (bounded : ∀ sample ∈ original.samples, Mesh.meetsCover sample.box cover = true →
      let discrepancy := (Mesh.signedMembership (fun index tag =>
        enclosedInverseMem (inverse (word.get index)) (boxes (word.get index)) (enclosures (word.get index)) tag)
          (fun index => orientation (word.get index)) sample.tag.point -
          (if inside sample.tag.point then 1 else 0)) * sample.value;
      -ceiling ≤ discrepancy ∧ discrepancy ≤ ceiling) :
    let difference := sumFin (fun index => orientation (word.get index) *
      (original.mask fun tag =>
        enclosedInverseMem (inverse (word.get index)) (boxes (word.get index))
          (enclosures (word.get index)) tag).total) - (original.mask inside).total;
    let allowance := (cover.map fun candidate => Box.Content.boxContent
      (candidate.enlarge margin marginNonnegative)).sum * ceiling;
    -allowance ≤ difference ∧ difference ≤ allowance :=
  original.signedMasks_reference_bounds (fun index tag =>
    enclosedInverseMem (inverse (word.get index)) (boxes (word.get index)) (enclosures (word.get index)) tag)
    (fun index => orientation (word.get index)) inside cover
    marginNonnegative ceilingNonnegative fine (fun sample member offCover =>
      let valid := clear sample member offCover
      imageMultiplicity_partition physicalInjective charts admitted enclosed agrees images coverage disjoint cross
        unique orientation positive inside within sample.tag.point valid.1 valid.2) bounded

end Purelib.Geometry.Surfaces.Atlas.Chart

end
