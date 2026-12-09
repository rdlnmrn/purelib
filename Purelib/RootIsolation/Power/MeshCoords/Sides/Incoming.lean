module

public import Purelib.RootIsolation.Power.MeshCoords.Sides

/-! # Native incoming sheet for a retained signed leaf side -/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates

open Purelib.Data
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank (Entry)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial ambient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree} {mesh : Mesh budget}

/-- Read the signed incoming sheet for an original lower-left leaf label.

The original bottom, right and top matchings carry the supplied label to
this side's native start. A reversed request applies the same selected
entry's forward matching to obtain the corresponding signed start label.
-/
public def sideIncoming (bank : EdgeBank mesh) (coordinates : Coordinates mesh)
    (row : Fin coordinates.count) (side : Fin 4) (entry : Entry mesh.vertices)
    (reversed : Bool) (sheet : Fin degree.value) : Fin degree.value :=
  let positive := match side.val with
    | 0 => sheet
    | 1 => (bank.leafEntry coordinates.count coordinates.count_eq row 0).matching.forward sheet
    | 2 =>
        let bottom := bank.leafEntry coordinates.count coordinates.count_eq row 0
        let right := bank.leafEntry coordinates.count coordinates.count_eq row 1
        right.matching.forward (bottom.matching.forward sheet)
    | _ =>
        let bottom := bank.leafEntry coordinates.count coordinates.count_eq row 0
        let right := bank.leafEntry coordinates.count coordinates.count_eq row 1
        let top := bank.leafEntry coordinates.count coordinates.count_eq row 2
        top.matching.forward (right.matching.forward (bottom.matching.forward sheet))
  if reversed then entry.matching.forward positive else positive

/-- The selected signed incoming label recovers the exact supplied leaf sheet. -/
public theorem sideSheet_sideIncoming (bank : EdgeBank mesh) (coordinates : Coordinates mesh)
    (row : Fin coordinates.count) (side : Fin 4) (entry : Entry mesh.vertices)
    (reversed : Bool) (sheet : Fin degree.value) :
    sideSheet bank coordinates row side entry reversed
      (sideIncoming bank coordinates row side entry reversed sheet) = sheet := by
  let bottom := (bank.leafEntry coordinates.count coordinates.count_eq row 0).matching
  let right := (bank.leafEntry coordinates.count coordinates.count_eq row 1).matching
  let top := (bank.leafEntry coordinates.count coordinates.count_eq row 2).matching
  let a := bottom.forward sheet
  let b := right.forward a
  let c := top.forward b
  let read (positive : Fin degree.value) :=
    entry.sourceSheet_from_positive reversed positive
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible)))) side
  · exact read sheet
  · exact (congrArg bottom.backward (read a)).trans (bottom.backward_forward sheet)
  · exact (congrArg (fun label => bottom.backward (right.backward label)) (read b)).trans
      ((congrArg bottom.backward (right.backward_forward a)).trans (bottom.backward_forward sheet))
  · exact (congrArg (fun label => bottom.backward (right.backward (top.backward label))) (read c)).trans
      ((congrArg (fun label => bottom.backward (right.backward label)) (top.backward_forward b)).trans
        ((congrArg bottom.backward (right.backward_forward a)).trans (bottom.backward_forward sheet)))

/-- Every original leaf label occurs under the same signed-sheet readback. -/
public theorem sideSheet_surjective (bank : EdgeBank mesh) (coordinates : Coordinates mesh)
    (row : Fin coordinates.count) (side : Fin 4) (entry : Entry mesh.vertices) (reversed : Bool) :
    Function.Surjective (sideSheet bank coordinates row side entry reversed) :=
  fun sheet => ⟨sideIncoming bank coordinates row side entry reversed sheet,
    sideSheet_sideIncoming bank coordinates row side entry reversed sheet⟩

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates
