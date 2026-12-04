module

public import Purelib.Geometry.Surfaces.Atlas.Coverage
public import Purelib.Data.List.CountWhere
public import Purelib.Data.Rat.Sign.Basic
import Purelib.Data.Int.Arithmetic

/-!
# Interior fibers and signed occurrences of original chart cells

The original coverage preimage supplies the only selected cell and parameter.
Separation and injectivity identify its genuine interior fiber. The original
word retains its multiplicity, and the retained Jacobian determines its sign.
Boundary images, including collapsed parameter edges, remain explicit.
-/

public section

namespace Purelib.Geometry.Surfaces.Atlas

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.Data.List.CountWhere
open Purelib.Data.Rat.Sign
open Purelib.Data.Int

universe u v

variable {Ambient : Type u} {Cell : Type v} {faceCount : Nat}
    {position : Fin faceCount → Point Rational → Ambient} {cellFace : Cell → Fin faceCount}
    {boxes : Cell → Box} {maps : Cell → RationalMap} {word : List Cell}

/-- Boundary images retain an actual closed-box preimage outside its open parameter box.

The witness keeps the original cell, face, map domain and physical image
equation. In particular, a collapsed parameter edge is retained as boundary
geometry rather than discarded by an inverse-Jacobian assumption.
-/
@[expose] def CellBoundary (position : Fin faceCount → Point Rational → Ambient) (cellFace : Cell → Fin faceCount)
    (boxes : Cell → Box) (maps : Cell → RationalMap) (word : List Cell)
    (face : Fin faceCount) (ambient : Ambient) : Prop :=
  ∃ saved : CellPreimage position cellFace boxes maps word face ambient,
    ¬ (boxes saved.1).StrictContains ⟨saved.2.val.x, saved.2.val.y⟩

/-- Distinct active cells of one original face have disjoint admitted open-box images. -/
@[expose] def CellDisjoint (position : Fin faceCount → Point Rational → Ambient) (cellFace : Cell → Fin faceCount)
    (boxes : Cell → Box) (maps : Cell → RationalMap) (word : List Cell) : Prop :=
  ∀ first, first ∈ word → ∀ last, last ∈ word → first ≠ last → cellFace first = cellFace last →
    ∀ firstPoint : Point Rational, (boxes first).StrictContains ⟨firstPoint.x, firstPoint.y⟩ →
      (maps first).Defined firstPoint →
    ∀ lastPoint : Point Rational, (boxes last).StrictContains ⟨lastPoint.x, lastPoint.y⟩ →
      (maps last).Defined lastPoint →
        position (cellFace first) ((maps first).eval firstPoint) ≠
          position (cellFace last) ((maps last).eval lastPoint)

/-- Each active original cell has unique admitted parameters on its open box. -/
@[expose] def CellInjective (position : Fin faceCount → Point Rational → Ambient) (cellFace : Cell → Fin faceCount)
    (boxes : Cell → Box) (maps : Cell → RationalMap) (word : List Cell) : Prop :=
  ∀ cell, cell ∈ word → ∀ first last : Point Rational,
    (boxes cell).StrictContains ⟨first.x, first.y⟩ → (maps cell).Defined first →
    (boxes cell).StrictContains ⟨last.x, last.y⟩ → (maps cell).Defined last →
    position (cellFace cell) ((maps cell).eval first) = position (cellFace cell) ((maps cell).eval last) →
      first = last

/-- Cells assigned to different original faces have disjoint admitted open-box images.

This geometric condition complements within-face separation. It concerns
the actual physical images, so two chart labels alone cannot assert that
their original cells are distinct physical occurrences.
-/
@[expose] def CellFacesDisjoint (position : Fin faceCount → Point Rational → Ambient)
    (cellFace : Cell → Fin faceCount) (boxes : Cell → Box) (maps : Cell → RationalMap) (word : List Cell) : Prop :=
  ∀ first, first ∈ word → ∀ last, last ∈ word → cellFace first ≠ cellFace last →
    ∀ firstPoint : Point Rational, (boxes first).StrictContains ⟨firstPoint.x, firstPoint.y⟩ →
      (maps first).Defined firstPoint →
    ∀ lastPoint : Point Rational, (boxes last).StrictContains ⟨lastPoint.x, lastPoint.y⟩ →
      (maps last).Defined lastPoint →
        position (cellFace first) ((maps first).eval firstPoint) ≠
          position (cellFace last) ((maps last).eval lastPoint)

namespace Chart

variable {coordinates : Fin faceCount → Ambient → Point Rational}
    {domains : Fin faceCount → Point Rational → Prop} {regions : Fin faceCount → Ambient → Prop}

/-- Original chart inverses transport native cell separation to the same physical faces.

Native closed-cell images give the actual chart-domain evidence for each
original mapped parameter. The inverse chart identifies native points only
after both physical images are known to use the same original face.
-/
theorem cellDisjoint (charts : ∀ face, Chart (position face) (coordinates face) (domains face) (regions face))
    (nativeImages : CellImages (fun _ point => point) domains cellFace boxes maps word)
    (native : CellDisjoint (fun _ point => point) cellFace boxes maps word) :
    CellDisjoint position cellFace boxes maps word := by
  intro first firstMember last lastMember different sameFace firstPoint firstInside firstDefined
    lastPoint lastInside lastDefined same
  have firstDomain := (nativeImages first firstMember firstPoint firstInside.contains).2
  have lastDomain : domains (cellFace first) ((maps last).eval lastPoint) :=
    sameFace.symm ▸ (nativeImages last lastMember lastPoint lastInside.contains).2
  have physical : position (cellFace first) ((maps first).eval firstPoint) =
      position (cellFace first) ((maps last).eval lastPoint) :=
    same.trans (congrArg (fun face => position face ((maps last).eval lastPoint)) sameFace).symm
  have nativeSame := (charts (cellFace first)).coordinates_unique firstDomain lastDomain physical
  exact native first firstMember last lastMember different sameFace firstPoint firstInside firstDefined
    lastPoint lastInside lastDefined nativeSame

/-- Original chart inverses transport native parameter injectivity to physical cell images.

The same active cell, its mapped points, the actual chart domain and both
original parameter bounds are retained. No injectivity is inferred across
distinct face charts.
-/
theorem cellInjective (charts : ∀ face, Chart (position face) (coordinates face) (domains face) (regions face))
    (nativeImages : CellImages (fun _ point => point) domains cellFace boxes maps word)
    (native : CellInjective (fun _ point => point) cellFace boxes maps word) :
    CellInjective position cellFace boxes maps word := by
  intro cell member first last firstInside firstDefined lastInside lastDefined same
  have firstDomain := (nativeImages cell member first firstInside.contains).2
  have lastDomain := (nativeImages cell member last lastInside.contains).2
  have nativeSame := (charts (cellFace cell)).coordinates_unique firstDomain lastDomain same
  exact native cell member first last firstInside firstDefined lastInside lastDefined nativeSame

end Chart

namespace CellPreimage

variable {face : Fin faceCount} {ambient : Ambient}

/-- The retained preimage reads its physical point in its original assigned face. -/
theorem image_eq (saved : CellPreimage position cellFace boxes maps word face ambient) :
    position (cellFace saved.1) ((maps saved.1).eval saved.2.val) = ambient :=
  (congrArg (fun index => position index ((maps saved.1).eval saved.2.val)) saved.2.property.2.1).trans
    saved.2.property.2.2.2.2

/-- Away from actual boundary images, every retained closed preimage is in its open box. -/
theorem strict_of_not_boundary (saved : CellPreimage position cellFace boxes maps word face ambient)
    (regular : ¬ CellBoundary position cellFace boxes maps word face ambient) :
    (boxes saved.1).StrictContains ⟨saved.2.val.x, saved.2.val.y⟩ := by
  let : Decidable ((boxes saved.1).StrictContains ⟨saved.2.val.x, saved.2.val.y⟩) := by
    unfold Box.StrictContains
    infer_instance
  by_cases strict : (boxes saved.1).StrictContains ⟨saved.2.val.x, saved.2.val.y⟩
  · exact strict
  · exact False.elim (regular ⟨saved, strict⟩)

variable [DecidableEq Cell]

/-- Separation identifies the original cell of two preimages away from boundary images. -/
theorem same_cell (first last : CellPreimage position cellFace boxes maps word face ambient)
    (disjoint : CellDisjoint position cellFace boxes maps word)
    (regular : ¬ CellBoundary position cellFace boxes maps word face ambient) : first.1 = last.1 := by
  by_cases same : first.1 = last.1
  · exact same
  · have different := disjoint first.1 first.2.property.1 last.1 last.2.property.1 same
      (first.2.property.2.1.trans last.2.property.2.1.symm)
      first.2.val (first.strict_of_not_boundary regular) first.2.property.2.2.2.1
      last.2.val (last.strict_of_not_boundary regular) last.2.property.2.2.2.1
    exact False.elim (different (first.image_eq.trans last.image_eq.symm))

/-- Injectivity identifies the actual saved parameters once separation identifies their original cell. -/
theorem same_parameter (first last : CellPreimage position cellFace boxes maps word face ambient)
    (disjoint : CellDisjoint position cellFace boxes maps word)
    (injective : CellInjective position cellFace boxes maps word)
    (regular : ¬ CellBoundary position cellFace boxes maps word face ambient) : first.2.val = last.2.val := by
  have cells := first.same_cell last disjoint regular
  rcases first with ⟨firstCell, firstPoint⟩
  rcases last with ⟨lastCell, lastPoint⟩
  change firstCell = lastCell at cells
  cases cells
  exact injective firstCell firstPoint.property.1 firstPoint.val lastPoint.val
    (strict_of_not_boundary ⟨firstCell, firstPoint⟩ regular) firstPoint.property.2.2.2.1
    (strict_of_not_boundary ⟨firstCell, lastPoint⟩ regular) lastPoint.property.2.2.2.1
    ((image_eq ⟨firstCell, firstPoint⟩).trans (image_eq ⟨firstCell, lastPoint⟩).symm)

/-- Equality with the saved cell classifies the actual interior fiber on the original face.

The classification concerns the original maps and their admitted parameters.
It therefore justifies counting the retained equality test instead of querying
an unrelated inverse or treating coverage alone as a multiplicity assertion.
-/
theorem interior_fiber (saved : CellPreimage position cellFace boxes maps word face ambient)
    (disjoint : CellDisjoint position cellFace boxes maps word)
    (regular : ¬ CellBoundary position cellFace boxes maps word face ambient)
    (cell : Cell) (member : cell ∈ word) :
    (cellFace cell = face ∧ ∃ point : Point Rational,
      (boxes cell).StrictContains ⟨point.x, point.y⟩ ∧ (maps cell).Defined point ∧
        position (cellFace cell) ((maps cell).eval point) = ambient) ↔ cell = saved.1 := by
  constructor
  · rintro ⟨assigned, point, inside, defined, image⟩
    have atFace : position face ((maps cell).eval point) = ambient :=
      (congrArg (fun index => position index ((maps cell).eval point)) assigned).symm.trans image
    let other : CellPreimage position cellFace boxes maps word face ambient :=
      ⟨cell, point, member, assigned, inside.contains, defined, atFace⟩
    exact other.same_cell saved disjoint regular
  · intro same
    cases same
    exact ⟨saved.2.property.2.1, saved.2.val, saved.strict_of_not_boundary regular,
      saved.2.property.2.2.2.1, saved.image_eq⟩

/-- Count occurrences of the selected original cell in its unchanged word.

The finite equality test preserves repeated occurrences. The interior-fiber
law supplies its geometric interpretation when the original cells separate.
-/
@[expose] def occurrenceCount (saved : CellPreimage position cellFace boxes maps word face ambient) : Nat :=
  listCountWhere word (fun cell => decide (cell = saved.1))

/-- An original duplicate-free cell word counts its saved member exactly once. -/
theorem occurrenceCount_one (saved : CellPreimage position cellFace boxes maps word face ambient)
    (unique : word.Nodup) : saved.occurrenceCount = 1 :=
  listCountWhere_eq_one_of_eq_target inferInstance word unique saved.1 saved.2.property.1

/-- The original Jacobian sign weights the count of the original saved cell occurrences. -/
@[expose] def signedOccurrenceCount (saved : CellPreimage position cellFace boxes maps word face ambient)
    (expressions : ∀ cell, RationalMap.Expressions (maps cell)) : Int :=
  Basic.sign ((expressions saved.1).determinant.eval (Point.environment saved.2.val)) *
    Int.ofNat saved.occurrenceCount

/-- A duplicate-free word has the sign of the actual saved original Jacobian. -/
theorem signedOccurrenceCount_sign (saved : CellPreimage position cellFace boxes maps word face ambient)
    (expressions : ∀ cell, RationalMap.Expressions (maps cell)) (unique : word.Nodup) :
    saved.signedOccurrenceCount expressions =
      Basic.sign ((expressions saved.1).determinant.eval (Point.environment saved.2.val)) := by
  dsimp only [signedOccurrenceCount]
  rewrite [saved.occurrenceCount_one unique]
  exact Arithmetic.mul_one _

/-- A collapsed original Jacobian contributes zero regardless of repeated word occurrences. -/
theorem signedOccurrenceCount_zero (saved : CellPreimage position cellFace boxes maps word face ambient)
    (expressions : ∀ cell, RationalMap.Expressions (maps cell))
    (collapsed : (expressions saved.1).determinant.eval (Point.environment saved.2.val) = 0) :
    saved.signedOccurrenceCount expressions = 0 := by
  dsimp only [signedOccurrenceCount]
  rewrite [collapsed, Basic.sign_zero]
  exact Arithmetic.zero_mul _

/-- A negatively oriented duplicate-free original fiber has signed occurrence count minus one. -/
theorem signedOccurrenceCount_negative (saved : CellPreimage position cellFace boxes maps word face ambient)
    (expressions : ∀ cell, RationalMap.Expressions (maps cell)) (unique : word.Nodup)
    (negative : (expressions saved.1).determinant.eval (Point.environment saved.2.val) < 0) :
    saved.signedOccurrenceCount expressions = -1 :=
  (saved.signedOccurrenceCount_sign expressions unique).trans (Basic.sign_of_neg negative)

/-- Distinct retained queries give the same signed occurrence count on a separated injective interior fiber. -/
theorem signedOccurrenceCount_independent
    (first last : CellPreimage position cellFace boxes maps word face ambient)
    (expressions : ∀ cell, RationalMap.Expressions (maps cell))
    (disjoint : CellDisjoint position cellFace boxes maps word)
    (injective : CellInjective position cellFace boxes maps word)
    (regular : ¬ CellBoundary position cellFace boxes maps word face ambient) :
    first.signedOccurrenceCount expressions = last.signedOccurrenceCount expressions := by
  have cells := first.same_cell last disjoint regular
  have points := first.same_parameter last disjoint injective regular
  have determinants : (expressions first.1).determinant.eval (Point.environment first.2.val) =
      (expressions last.1).determinant.eval (Point.environment last.2.val) :=
    (congrArg (fun cell => (expressions cell).determinant.eval (Point.environment first.2.val)) cells).trans
      (congrArg (fun point => (expressions last.1).determinant.eval (Point.environment point)) points)
  have counts : first.occurrenceCount = last.occurrenceCount :=
    congrArg (fun cell => listCountWhere word (fun entry => decide (entry = cell))) cells
  dsimp only [signedOccurrenceCount]
  rewrite [determinants, counts]
  rfl

/-- Actual separated injective cells of positive Jacobian have signed interior multiplicity one.

The same retained preimage classifies every original active cell fiber and
all its parameters. Its computed signed occurrence count is one. No integral
or source comparison is an input or conclusion of this geometric law.
-/
theorem multiplicity_one (saved : CellPreimage position cellFace boxes maps word face ambient)
    (expressions : ∀ cell, RationalMap.Expressions (maps cell))
    (disjoint : CellDisjoint position cellFace boxes maps word)
    (injective : CellInjective position cellFace boxes maps word)
    (regular : ¬ CellBoundary position cellFace boxes maps word face ambient) (unique : word.Nodup)
    (positive : 0 < (expressions saved.1).determinant.eval (Point.environment saved.2.val)) :
    (∀ other : CellPreimage position cellFace boxes maps word face ambient,
      other.1 = saved.1 ∧ other.2.val = saved.2.val) ∧
    (∀ cell, cell ∈ word → ((cellFace cell = face ∧ ∃ point : Point Rational,
      (boxes cell).StrictContains ⟨point.x, point.y⟩ ∧ (maps cell).Defined point ∧
        position (cellFace cell) ((maps cell).eval point) = ambient) ↔ cell = saved.1)) ∧
    saved.signedOccurrenceCount expressions = 1 := by
  refine ⟨fun other => ⟨other.same_cell saved disjoint regular,
    other.same_parameter saved disjoint injective regular⟩, saved.interior_fiber disjoint regular, ?_⟩
  exact (saved.signedOccurrenceCount_sign expressions unique).trans (Basic.sign_of_pos positive)

/-- Within-face and cross-face separation identify original cells of independently retained physical preimages. -/
theorem same_cell_across {otherFace : Fin faceCount}
    (first : CellPreimage position cellFace boxes maps word face ambient)
    (last : CellPreimage position cellFace boxes maps word otherFace ambient)
    (disjoint : CellDisjoint position cellFace boxes maps word)
    (facesDisjoint : CellFacesDisjoint position cellFace boxes maps word)
    (regular : ∀ index, ¬ CellBoundary position cellFace boxes maps word index ambient) : first.1 = last.1 := by
  by_cases same : first.1 = last.1
  · exact same
  · by_cases sameFace : cellFace first.1 = cellFace last.1
    · have different := disjoint first.1 first.2.property.1 last.1 last.2.property.1 same sameFace
        first.2.val (first.strict_of_not_boundary (regular face)) first.2.property.2.2.2.1
        last.2.val (last.strict_of_not_boundary (regular otherFace)) last.2.property.2.2.2.1
      exact False.elim (different (first.image_eq.trans last.image_eq.symm))
    · have different := facesDisjoint first.1 first.2.property.1 last.1 last.2.property.1 sameFace
        first.2.val (first.strict_of_not_boundary (regular face)) first.2.property.2.2.2.1
        last.2.val (last.strict_of_not_boundary (regular otherFace)) last.2.property.2.2.2.1
      exact False.elim (different (first.image_eq.trans last.image_eq.symm))

/-- Genuine cell separation and injectivity recover the same parameter even from distinct face-indexed queries. -/
theorem same_parameter_across {otherFace : Fin faceCount}
    (first : CellPreimage position cellFace boxes maps word face ambient)
    (last : CellPreimage position cellFace boxes maps word otherFace ambient)
    (disjoint : CellDisjoint position cellFace boxes maps word)
    (facesDisjoint : CellFacesDisjoint position cellFace boxes maps word)
    (injective : CellInjective position cellFace boxes maps word)
    (regular : ∀ index, ¬ CellBoundary position cellFace boxes maps word index ambient) : first.2.val = last.2.val := by
  have cells := first.same_cell_across last disjoint facesDisjoint regular
  have faces : face = otherFace :=
    first.2.property.2.1.symm.trans ((congrArg cellFace cells).trans last.2.property.2.1)
  cases faces
  exact first.same_parameter last disjoint injective (regular face)

/-- The original selected cell classifies physical interior fibers in every original face.

No face label is imposed on the tested fiber. Cross-face image separation
derives its agreement with the retained coverage query's actual cell.
-/
theorem global_interior_fiber (saved : CellPreimage position cellFace boxes maps word face ambient)
    (disjoint : CellDisjoint position cellFace boxes maps word)
    (facesDisjoint : CellFacesDisjoint position cellFace boxes maps word)
    (regular : ∀ index, ¬ CellBoundary position cellFace boxes maps word index ambient)
    (cell : Cell) (member : cell ∈ word) :
    (∃ point : Point Rational, (boxes cell).StrictContains ⟨point.x, point.y⟩ ∧ (maps cell).Defined point ∧
      position (cellFace cell) ((maps cell).eval point) = ambient) ↔ cell = saved.1 := by
  constructor
  · rintro ⟨point, inside, defined, image⟩
    let other : CellPreimage position cellFace boxes maps word (cellFace cell) ambient :=
      ⟨cell, point, member, rfl, inside.contains, defined, image⟩
    exact other.same_cell_across saved disjoint facesDisjoint regular
  · intro same
    cases same
    exact ⟨saved.2.val, saved.strict_of_not_boundary (regular face), saved.2.property.2.2.2.1, saved.image_eq⟩

/-- Separated original cells have the signed multiplicity of the saved Jacobian.

The original word and selected parameter classify every physical interior
fiber across faces. The computed occurrence count retains the actual sign,
including negative and collapsed determinants. Boundary images are excluded.
-/
theorem global_multiplicity_sign (saved : CellPreimage position cellFace boxes maps word face ambient)
    (expressions : ∀ cell, RationalMap.Expressions (maps cell))
    (disjoint : CellDisjoint position cellFace boxes maps word)
    (facesDisjoint : CellFacesDisjoint position cellFace boxes maps word)
    (injective : CellInjective position cellFace boxes maps word)
    (regular : ∀ index, ¬ CellBoundary position cellFace boxes maps word index ambient) (unique : word.Nodup) :
    (∀ otherFace (other : CellPreimage position cellFace boxes maps word otherFace ambient),
      other.1 = saved.1 ∧ other.2.val = saved.2.val) ∧
    (∀ cell, cell ∈ word → ((∃ point : Point Rational,
      (boxes cell).StrictContains ⟨point.x, point.y⟩ ∧ (maps cell).Defined point ∧
        position (cellFace cell) ((maps cell).eval point) = ambient) ↔ cell = saved.1)) ∧
    saved.signedOccurrenceCount expressions =
      Basic.sign ((expressions saved.1).determinant.eval (Point.environment saved.2.val)) :=
  ⟨fun _ other => ⟨other.same_cell_across saved disjoint facesDisjoint regular,
    other.same_parameter_across saved disjoint facesDisjoint injective regular⟩,
      saved.global_interior_fiber disjoint facesDisjoint regular, saved.signedOccurrenceCount_sign expressions unique⟩

/-- Actual separated faces and cells give signed multiplicity one for the full original physical cell word.

The result classifies every active cell's physical interior fiber, including
cells assigned to other faces, and identifies all original parameters.
The saved query, complete occurrence word and original Jacobian remain
unchanged. Boundary images remain excluded explicitly in every face.
-/
theorem global_multiplicity_one (saved : CellPreimage position cellFace boxes maps word face ambient)
    (expressions : ∀ cell, RationalMap.Expressions (maps cell))
    (disjoint : CellDisjoint position cellFace boxes maps word)
    (facesDisjoint : CellFacesDisjoint position cellFace boxes maps word)
    (injective : CellInjective position cellFace boxes maps word)
    (regular : ∀ index, ¬ CellBoundary position cellFace boxes maps word index ambient) (unique : word.Nodup)
    (positive : 0 < (expressions saved.1).determinant.eval (Point.environment saved.2.val)) :
    (∀ otherFace (other : CellPreimage position cellFace boxes maps word otherFace ambient),
      other.1 = saved.1 ∧ other.2.val = saved.2.val) ∧
    (∀ cell, cell ∈ word → ((∃ point : Point Rational,
      (boxes cell).StrictContains ⟨point.x, point.y⟩ ∧ (maps cell).Defined point ∧
        position (cellFace cell) ((maps cell).eval point) = ambient) ↔ cell = saved.1)) ∧
    saved.signedOccurrenceCount expressions = 1 := by
  have signed := saved.global_multiplicity_sign expressions disjoint facesDisjoint injective regular unique
  exact ⟨signed.1, signed.2.1, signed.2.2.trans (Basic.sign_of_pos positive)⟩

end CellPreimage

end Purelib.Geometry.Surfaces.Atlas

end
