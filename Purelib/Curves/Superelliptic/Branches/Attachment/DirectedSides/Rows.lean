module

public import Purelib.Curves.Superelliptic.Branches.Attachment
import Purelib.Curves.Superelliptic.Branches.Attachment.DirectedSides.Labels
import Purelib.Curves.Superelliptic.Branches.Attachment.DirectedSides.Coordinates
import Purelib.Data.Fin
import Purelib.Data.Fin.Family.Prefix

/-! # Vertex disjointness of different original branch-cap rows -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement

namespace LiftedMeshes.VertexPreparation.Collars.Caps

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized}

/-- Equal retained lifts of distinct blocks use the original shared prefix. -/
private theorem shared_of_equal_lifts {shared count : Nat} {sizes : Nat → Nat}
    {first last : Fin count} (different : first ≠ last)
    (left : Fin (shared + sizes first.val)) (right : Fin (shared + sizes last.val))
    (same : Fin.Family.lift shared count sizes first left = Fin.Family.lift shared count sizes last right) :
    ∃ ambient : Fin shared, Fin.Family.lift shared count sizes first left =
      Fin.castAdd (Fin.Family.total count sizes) ambient := by
  rcases Fin.addCases_split (leftSize := shared) (rightSize := sizes first.val) left with
    ⟨ambient, reading⟩ | ⟨inner, reading⟩
  · exact ⟨ambient, (congrArg (Fin.Family.lift shared count sizes first) reading).trans
      (Fin.Family.lift_shared shared count sizes first ambient)⟩
  · have firstRead := congrArg (Fin.Family.lift shared count sizes first) reading
    rcases Fin.addCases_split (leftSize := shared) (rightSize := sizes last.val) right with
      ⟨ambient, lastReading⟩ | ⟨other, lastReading⟩
    · exact (Fin.Family.lift_inner_ne_shared shared count sizes first inner ambient
        (firstRead.symm.trans (same.trans
          ((congrArg (Fin.Family.lift shared count sizes last) lastReading).trans
            (Fin.Family.lift_shared shared count sizes last ambient))))).elim
    · have paired := Fin.Family.lift_inner_eq_coordinate shared count sizes inner other
        (firstRead.symm.trans (same.trans (congrArg (Fin.Family.lift shared count sizes last) lastReading)))
      exact (different (congrArg Sigma.fst paired)).elim

/-- Distinct original mapped branch caps share no retained triangle vertex.

Appended labels identify their exact family in the original global block
table. Any shared-prefix corner lies in its own original branch box, and
distinct such boxes are strictly separated.
-/
public theorem row_starts_ne (first last : Fin caps.counts.count) (different : first ≠ last)
    (firstFace : Fin (rowTriangles fineRealized caps first).length)
    (lastFace : Fin (rowTriangles fineRealized caps last).length) (firstSide lastSide : Fin 3) :
    (((rowIndexed fineRealized caps first).triangulation.faces firstFace).edge firstSide).start ≠
      (((rowIndexed fineRealized caps last).triangulation.faces lastFace).edge lastSide).start := by
  intro same
  let counts := caps.counts
  let shared := fineRealized.vertices.count
  let firstHole := Fin.cast counts.count_eq first
  let lastHole := Fin.cast counts.count_eq last
  let firstRow := prepared.faces.holes[firstHole.val]'firstHole.isLt
  let lastRow := prepared.faces.holes[lastHole.val]'lastHole.isLt
  obtain ⟨left, leftRead⟩ := row_start_lift (caps := caps) first firstFace firstSide
  obtain ⟨right, rightRead⟩ := row_start_lift (caps := caps) last lastFace lastSide
  have lifted :
      Fin.Family.lift shared counts.count counts.sizes first left =
        Fin.Family.lift shared counts.count counts.sizes last right :=
    Fin.ext (congrArg (fun value : Fin (shared + counts.total) => value.val)
      (leftRead.symm.trans (same.trans rightRead)))
  obtain ⟨ambient, sharedRead⟩ := shared_of_equal_lifts different left right lifted
  have prefixRead : (((rowIndexed fineRealized caps first).triangulation.faces firstFace).edge firstSide).start =
      Fin.castAdd counts.total ambient :=
    leftRead.trans (congrArg (Fin.cast (congrArg (Nat.add shared) counts.total_eq.symm)) sharedRead)
  have firstInside := shared_corner_inside first firstFace firstSide ambient prefixRead
  have lastInside := shared_corner_inside last lastFace lastSide ambient (same.symm.trans prefixRead)
  have indexDistinct : firstRow.index ≠ lastRow.index := by
    intro equal
    rcases Nat.lt_trichotomy first.val last.val with before | value | after
    · exact List.Pairwise.pairwise_getElem prepared.faces.holes_pairwise _ _ firstHole.isLt lastHole.isLt before equal
    · exact different (Fin.ext value)
    · exact List.Pairwise.pairwise_getElem prepared.faces.holes_pairwise _ _
        lastHole.isLt firstHole.isLt after equal.symm
  have separated : firstRow.cell.box.Separated lastRow.cell.box := by
    rewrite [firstRow.cell_eq, lastRow.cell_eq]
    exact domains.val.bank.cells_separated firstRow.index lastRow.index indexDistinct
  exact separated.points_ne firstInside lastInside rfl

end LiftedMeshes.VertexPreparation.Collars.Caps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
