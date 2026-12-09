module

public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.SourceEdges
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # Pull an original signed contact back through the same injective cap attachment -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation

open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle Triangulation)
open Purelib.Topology.Surface.Sewing
open PrimitiveSewing (PrimitiveValues)
open SewnPrimitiveContacts (SourceEdge SourceContact)

variable {original target sourceCount count : Nat}
  {source : Triangulation original sourceCount} {vertex : Fin original → Fin target}
  {selected remaining : List (List (OrientedEdge original))}
  {triangles : Fin count → List (OrientedTriangle target)}
  (family : FamilyPreparation source vertex selected remaining count triangles)

/-- Two source occurrences of the attached family project to opposite directed sides. -/
@[expose] public def OppositeSources (right left : SourceEdge family.attachment.triangles.length) : Prop :=
  let faces := family.attachment.indexed.faces
  right.project faces = (left.project faces).reverse

/-- A signed contact retains only its two ordered sources and their proved projected reversal. -/
private theorem contact_eq {faceCount vertexCount : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}
    {first last : SourceContact faces} (left : first.left = last.left) (right : first.right = last.right) :
    first = last := by
  cases first
  cases last
  cases left
  cases right
  rfl

/-- Recover the contact of two strict original-prefix faces from their actual attached signed contact.

Both bounded source indices and ordered corner pairs come from the
supplied contact. Injectivity of the same original vertex inclusion
reflects the projected reversal. Attaching the result recovers the input.
-/
public def ordinaryContactPreimage (indexed : (row : Fin count) → BoundaryCaps.Indexed (triangles row))
    (vertexInjective : Function.Injective vertex) (actual : SourceContact family.attachment.indexed.faces)
    (leftSource : actual.left.source.val < sourceCount) (rightSource : actual.right.source.val < sourceCount) :
    {native : SourceContact source.faces // family.attachContact indexed native = actual} := by
  let left := family.ordinaryPreimage actual.left leftSource
  let right := family.ordinaryPreimage actual.right rightSource
  let liftEdge := VertexSewing.OrientedEdge.map vertex
  let attached (edge : SourceEdge family.attachment.triangles.length) := edge.project family.attachment.indexed.faces
  let first := left.val.project source.faces
  have leftRead : liftEdge first = attached actual.left :=
    (family.attachSource_project indexed left.val).symm.trans (congrArg attached left.property)
  have rightRead : liftEdge (right.val.project source.faces) = attached actual.right :=
    (family.attachSource_project indexed right.val).symm.trans (congrArg attached right.property)
  have reverse : liftEdge (right.val.project source.faces) = liftEdge first.reverse :=
    rightRead.trans (actual.opposite.trans
      ((congrArg OrientedEdge.reverse leftRead).symm.trans (VertexSewing.OrientedEdge.map_reverse vertex first).symm))
  let native : SourceContact source.faces :=
    ⟨left.val, right.val, VertexSewing.OrientedEdge.map_injective vertex vertexInjective reverse⟩
  have read := family.attachContact_sources indexed native
  exact ⟨native, contact_eq ((congrArg Prod.fst read).trans left.property)
    ((congrArg Prod.snd read).trans right.property)⟩

/-- The recovered ordinary contact keeps both original positive corner orders. -/
public theorem ordinaryContactPreimage_cyclic (indexed : (row : Fin count) → BoundaryCaps.Indexed (triangles row))
    (vertexInjective : Function.Injective vertex) (actual : SourceContact family.attachment.indexed.faces)
    (leftSource : actual.left.source.val < sourceCount) (rightSource : actual.right.source.val < sourceCount)
    (left : actual.left.last = cyclicSuccessor (by decide) actual.left.first)
    (right : actual.right.last = cyclicSuccessor (by decide) actual.right.first) :
    let native := (family.ordinaryContactPreimage indexed vertexInjective actual leftSource rightSource).val
    native.left.last = cyclicSuccessor (by decide) native.left.first ∧
      native.right.last = cyclicSuccessor (by decide) native.right.first :=
  ⟨left, right⟩

/-- Primitive mismatch is unchanged when both actual attached values read their original primitive table. -/
public theorem ordinaryContactPreimage_mismatch (indexed : (row : Fin count) → BoundaryCaps.Indexed (triangles row))
    (vertexInjective : Function.Injective vertex) (actual : SourceContact family.attachment.indexed.faces)
    (leftSource : actual.left.source.val < sourceCount) (rightSource : actual.right.source.val < sourceCount)
    (originalValues : Fin sourceCount → PrimitiveValues 3)
    (attachedValues : Fin family.attachment.triangles.length → PrimitiveValues 3)
    (reads : ∀ index, attachedValues (sourceIndex sourceCount count family index) = originalValues index) :
    let native := (family.ordinaryContactPreimage indexed vertexInjective actual leftSource rightSource).val
    actual.mismatch attachedValues = native.mismatch originalValues := by
  let recovered := family.ordinaryContactPreimage indexed vertexInjective actual leftSource rightSource
  have same := congrArg (fun contact : SourceContact family.attachment.indexed.faces =>
    contact.mismatch attachedValues) recovered.property
  exact same.symm.trans
    (family.attachContact_mismatch indexed recovered.val originalValues attachedValues
      (reads recovered.val.left.source) (reads recovered.val.right.source))

end Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation
