module

public import Purelib.Integration.Energy.AffineTriangle
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.NativeSources
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Gaussian.Norm.Basic

/-! # Primitive corner values on the original faces of an attached cap family -/

public section

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation

open Purelib.Data
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Integration.Energy
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceContact SourceEdge)
open PrimitiveSewing (PrimitiveValues)

variable {original target sourceCount count : Nat}
  {source : Stokes.Triangulation original sourceCount} {vertex : Fin original → Fin target}
  {selected remaining : List (List (Stokes.OrientedEdge original))}
  {triangles : Fin count → List (Stokes.OrientedTriangle target)}
  (family : FamilyPreparation source vertex selected remaining count triangles)
  (ordinary : Fin sourceCount → PrimitiveValues 3)
  (caps : (row : Fin count) → Fin (triangles row).length → PrimitiveValues 3)

/-- Read the original corner values for each face of the attached cap family.

The retained face decoder selects the ordinary bank or the same appended
cap row and its original local face. Each bank supplies all three corners
in their original order.
-/
def cornerValues (index : Fin family.attachment.triangles.length) : PrimitiveValues 3 :=
  let read (pos : Fin.Family.Coordinate count family.sizes) :=
    caps pos.1 (Fin.cast (family.size_eq pos.1) pos.2)
  Sum.elim ordinary read (decode sourceCount count family index)

/-- An embedded ordinary face reads all three corner values of its original primitive. -/
theorem cornerValues_ordinary (index : Fin sourceCount) :
    family.cornerValues ordinary caps (sourceIndex sourceCount count family index) =
      ordinary index := by
  let read (pos : Fin.Family.Coordinate count family.sizes) :=
    caps pos.1 (Fin.cast (family.size_eq pos.1) pos.2)
  exact congrArg (Sum.elim ordinary read) (decode_sourceIndex sourceCount count family index)

/-- An embedded cap face reads all three corner values of its original primitive. -/
theorem cornerValues_cap (row : Fin count) (index : Fin (triangles row).length) :
    family.cornerValues ordinary caps
        (capIndex sourceCount count family row (Fin.cast (family.size_eq row).symm index)) =
      caps row index := by
  let position := Fin.cast (family.size_eq row).symm index
  let read (pos : Fin.Family.Coordinate count family.sizes) :=
    caps pos.1 (Fin.cast (family.size_eq pos.1) pos.2)
  have native : Fin.cast (family.size_eq row) position = index := Fin.ext rfl
  exact (congrArg (Sum.elim ordinary read)
    (decode_capIndex sourceCount count family row position)).trans (congrArg (caps row) native)

/-- A property of both native corner banks holds at every face of the attached family.

Use the original ordered face decoder to read the entire corner vector.
The cap case retains the original row and face index.
-/
theorem cornerValues_of_native (property : PrimitiveValues 3 → Prop)
    (ordinaryProperty : ∀ original, property (ordinary original))
    (capProperty : ∀ row face, property (caps row face))
    (index : Fin family.attachment.triangles.length) : property (family.cornerValues ordinary caps index) := by
  let read (position : Fin.Family.Coordinate count family.sizes) :=
    caps position.1 (Fin.cast (family.size_eq position.1) position.2)
  change property (Sum.elim ordinary read (decode sourceCount count family index))
  cases decode sourceCount count family index with
  | inl original => exact ordinaryProperty original
  | inr position => exact capProperty position.1 (Fin.cast (family.size_eq position.1) position.2)

/-- A mixed contact mismatch reads the original ordinary and cap primitive increments.

The embedding equalities identify the two complete signed occurrences.
The corner tables retain the native order on both sides.
-/
theorem mixed_mismatch (contact : SourceContact family.attachment.indexed.faces)
    (first : SourceEdge sourceCount) (row : Fin count) (last : SourceEdge (triangles row).length)
    (firstRead : family.embedSource (.inl first) = contact.left)
    (lastRead : family.embedSource (.inr ⟨row, last⟩) = contact.right) :
    contact.mismatch (family.cornerValues ordinary caps) =
      normSq (first.increment ordinary + last.increment (caps row)) := by
  let values := family.cornerValues ordinary caps
  let increment (first last : Fin 3) (atFace : PrimitiveValues 3) : Canonical :=
    atFace last - atFace first
  have firstCorner := family.cornerValues_ordinary ordinary caps first.source
  have lastCorner := family.cornerValues_cap ordinary caps row last.source
  have firstIncrement : contact.left.increment values = first.increment ordinary :=
    (congrArg (fun edge => edge.increment values) firstRead).symm.trans
      (congrArg (increment first.first first.last) firstCorner)
  have lastIncrement : contact.right.increment values = last.increment (caps row) :=
    (congrArg (fun edge => edge.increment values) lastRead).symm.trans
      (congrArg (increment last.first last.last) lastCorner)
  exact congrArg normSq (congrArg₂ (fun first last : Canonical => first + last) firstIncrement lastIncrement)

/-- The signed energy of the attached corner table retains every ordinary and every appended face once.

The ordinary summands read the original table exactly; the suffix consists
of the actual cap occurrences in their unchanged attached order. The
identity can be applied again when a further attached chart family uses
this table as its own retained ordinary source.
-/
theorem cornerEnergy_sum :
    let energy (values : PrimitiveValues 3) :=
      AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (values 0))
        (Polygon.energyPrimitivePoint (values 1)) (Polygon.energyPrimitivePoint (values 2))
    let total (face : Fin family.attachment.triangles.length) := energy (family.cornerValues ordinary caps face)
    sumFin total = sumFin (fun index => energy (ordinary index)) +
      sumFin (fun index : Fin family.total => total (Fin.cast family.length_eq (Fin.natAdd sourceCount index))) := by
  intro energy total
  let attached (index : Fin (sourceCount + family.total)) := total (Fin.cast family.length_eq index)
  have ordinarySumRead := sumFin_congr (fun index => congrArg energy (family.cornerValues_ordinary ordinary caps index))
  calc
    sumFin total = sumFin attached := (sumFin_cast family.length_eq total).symm
    _ = sumFin (fun index => attached (Fin.castAdd family.total index)) +
        sumFin (fun index => attached (Fin.natAdd sourceCount index)) := sumFin_split attached
    _ = _ := congrArg (fun left => left + sumFin (fun index => attached (Fin.natAdd sourceCount index))) ordinarySumRead

/-- Replacing a chosen ordinary face changes only its original prefix summand in the attached energy.

The replacement is applied at the actual original source index. The
appended cap or reciprocal chart faces retain their original complete
signed sum; no appended face can share the chosen prefix position.
-/
theorem cornerEnergy_replace_source_sum (originalIndex : Fin sourceCount) (replacement : Rat.Fraction.Rational) :
    let energy (values : PrimitiveValues 3) :=
      AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (values 0))
        (Polygon.energyPrimitivePoint (values 1)) (Polygon.energyPrimitivePoint (values 2))
    let total (face : Fin family.attachment.triangles.length) := energy (family.cornerValues ordinary caps face)
    let chosen := sourceIndex sourceCount count family originalIndex
    sumFin (fun face => if face = chosen then replacement else total face) =
      sumFin (fun face => if face = originalIndex then replacement else energy (ordinary face)) +
        sumFin (fun face : Fin family.total => total (Fin.cast family.length_eq (Fin.natAdd sourceCount face))) := by
  intro energy total chosen
  let updated (face : Fin family.attachment.triangles.length) := if face = chosen then replacement else total face
  let attached (face : Fin (sourceCount + family.total)) := updated (Fin.cast family.length_eq face)
  have originalRead (index : Fin sourceCount) : attached (Fin.castAdd family.total index) =
      (if index = originalIndex then replacement else energy (ordinary index)) := by
    let included := sourceIndex sourceCount count family index
    change (if included = chosen then replacement else total included) = _
    by_cases same : index = originalIndex
    · have atChosen : included = chosen := congrArg (sourceIndex sourceCount count family) same
      rw [ite_eq_left atChosen, ite_eq_left same]
    · have remaining : included ≠ chosen := by
        intro read
        have scalar : index.val = originalIndex.val :=
          congrArg (fun index : Fin family.attachment.triangles.length => index.val) read
        exact same (Fin.ext scalar)
      rw [ite_eq_right remaining, ite_eq_right same]
      exact congrArg energy (family.cornerValues_ordinary ordinary caps index)
  have appendedRead (index : Fin family.total) :
      attached (Fin.natAdd sourceCount index) = total (Fin.cast family.length_eq (Fin.natAdd sourceCount index)) := by
    let included := Fin.cast family.length_eq (Fin.natAdd sourceCount index)
    have remaining : included ≠ chosen := by
      intro same
      have scalar : sourceCount + index.val = originalIndex.val := congrArg Fin.val same
      have impossible : sourceCount + index.val < sourceCount := scalar.symm ▸ originalIndex.isLt
      exact Nat.not_lt_of_ge (Nat.le_add_right sourceCount index.val) impossible
    exact ite_eq_right remaining
  calc
    sumFin updated = sumFin attached := (sumFin_cast family.length_eq updated).symm
    _ = sumFin (fun index => attached (Fin.castAdd family.total index)) +
        sumFin (fun index => attached (Fin.natAdd sourceCount index)) := sumFin_split attached
    _ = _ := congrArg₂ (· + ·) (sumFin_congr originalRead) (sumFin_congr appendedRead)

end Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation

end
