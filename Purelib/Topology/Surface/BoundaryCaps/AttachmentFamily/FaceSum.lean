module

public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.NativeSources
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Family

/-! # Finite sums over the original attached faces and their native rows -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation

open Purelib.Data
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Topology.Polygon

variable {original target sourceCount count : Nat}
  {source : Stokes.Triangulation original sourceCount} {vertex : Fin original → Fin target}
  {selected remaining : List (List (Stokes.OrientedEdge original))}
  {triangles : Fin count → List (Stokes.OrientedTriangle target)}
  (family : FamilyPreparation source vertex selected remaining count triangles)

/-- Sum a reading over the original prefix and all native attached rows.

The two readbacks identify the exact embedded indices. The retained
family size equalities transport the finite sums without changing any
original occurrence or omitting an empty row.
-/
public theorem sum_faces_by_row {K : Type*} [CommRing K]
    (values : Fin family.attachment.triangles.length → K)
    (ordinary : Fin sourceCount → K) (caps : (row : Fin count) → Fin (triangles row).length → K)
    (sourceRead : ∀ index, values (sourceIndex sourceCount count family index) = ordinary index)
    (rowRead : ∀ row face, values (capIndex sourceCount count family row (Fin.cast (family.size_eq row).symm face)) =
      caps row face) :
    sumFin values = sumFin ordinary + sumFin (fun row => sumFin (caps row)) := by
  let suffix (index : Fin family.total) :=
    values (Fin.cast family.length_eq (Fin.natAdd sourceCount index))
  let block (row : Fin count) (index : Fin (family.sizes row.val)) :=
    caps row (Fin.cast (family.size_eq row) index)
  let flat (index : Fin (Fin.Family.total count family.sizes)) :=
    let position := Fin.Family.decode count family.sizes index
    block position.1 position.2
  have native (index : Fin family.total) : suffix index = flat (Fin.cast family.total_eq index) := by
    let position := Fin.Family.decode count family.sizes (Fin.cast family.total_eq index)
    let face := Fin.cast (family.size_eq position.1) position.2
    have localRead : Fin.cast (family.size_eq position.1).symm face = position.2 := Fin.ext rfl
    have encoded : Fin.Family.encode count family.sizes ⟨position.1, position.2⟩ =
        Fin.cast family.total_eq index := Fin.Family.encode_decode _ _ _
    have included : capIndex sourceCount count family position.1
        (Fin.cast (family.size_eq position.1).symm face) =
          Fin.cast family.length_eq (Fin.natAdd sourceCount index) := by
      rw [localRead]
      change Fin.cast family.length_eq (Fin.natAdd sourceCount
        (Fin.cast family.total_eq.symm (Fin.Family.encode count family.sizes ⟨position.1, position.2⟩))) =
          Fin.cast family.length_eq (Fin.natAdd sourceCount index)
      exact congrArg (fun flat => Fin.cast family.length_eq (Fin.natAdd sourceCount flat))
        ((congrArg (Fin.cast family.total_eq.symm) encoded).trans (Fin.ext rfl))
    exact (congrArg values included.symm).trans (rowRead position.1 face)
  have capSum : sumFin suffix = sumFin (fun row => sumFin (caps row)) := calc
    _ = sumFin (fun index => flat (Fin.cast family.total_eq index)) := sumFin_congr native
    _ = sumFin flat := sumFin_cast family.total_eq flat
    _ = sumFin (fun row => sumFin (block row)) := sumFin_family count family.sizes block
    _ = _ := sumFin_congr (fun row => sumFin_cast (family.size_eq row) (caps row))
  let allFaces (index : Fin (sourceCount + family.total)) := values (Fin.cast family.length_eq index)
  have ordinarySum := sumFin_congr sourceRead
  calc
    sumFin values = sumFin allFaces := (sumFin_cast family.length_eq values).symm
    _ = sumFin (fun index => allFaces (Fin.castAdd family.total index)) + sumFin suffix := sumFin_split allFaces
    _ = _ := congrArg₂ (· + ·) ordinarySum capSum

end Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation
