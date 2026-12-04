module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactSweep.PivotCutKeptWallFan
-- Read directly the original attachment's two adjacent-corner equalities.
import Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior.Gluing
import Purelib.Topology.Surface.Triangulation.EdgeSplit.Gluing

/-! # Unchanged original face occurrences in the replayed fan wall -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactArc.PivotCut.KeptWall.Fan

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon.Stokes (Triangulation)
open Purelib.Topology.Surface.Triangulation
open Insertion (oldVertex)

variable {model : Sparse Rational 2} {source}
variable {cell lowCell highCell : ClipCell model source} {axis : Axis} {depth childDepth : Nat}
variable {parent : ContactArc cell axis depth}
variable {low : ContactTurn.AtDepth lowCell childDepth} {high : ContactTurn.AtDepth highCell childDepth}
variable {cut : parent.PivotCut low high} {wall : cut.KeptWall}
variable {vertices faces : Nat} {owner : Triangulation vertices (faces + 1)}
variable {gluing : Gluing owner} {checked : Incidence gluing} {points : Fin vertices → Canonical}
variable (fan : wall.Fan checked points)

/-- The first retained exterior corner is the original predecessor of the targeted radial occurrence. -/
private theorem first_source :
    checked.corner (.boundary fan.first) = (checked.corner (.interior fan.radial fan.reversed)).previous := by
  let first := checked.corner (.boundary fan.first)
  have radial : checked.corner (.interior fan.radial fan.reversed) = first.next :=
    (congrArg checked.corner fan.fit.2.1).symm.trans (checked.corner_slot first.next)
  rw [radial, Corner.previous_next]

/-- The other retained exterior corner follows the opposite original radial occurrence. -/
private theorem second_source :
    checked.corner (.boundary fan.second) = (checked.corner (.interior fan.radial (!fan.reversed))).next := by
  let last := checked.corner (.boundary fan.second)
  have radial : checked.corner (.interior fan.radial (!fan.reversed)) = last.previous :=
    (congrArg checked.corner fan.fit.2.2.1).symm.trans (checked.corner_slot last.previous)
  rw [radial, Corner.next_previous]

/-- The first original outer side is carried into the actual earlier child of its own radial face. -/
public theorem first_image :
    fan.radialChecked.corner (.boundary fan.firstSlot) =
      ⟨EdgeSplit.Interior.childFace checked fan.radial (EdgeSplit.Interior.childPosition fan.reversed 0), 2⟩ := by
  let original := EdgeSplit.Interior.oldSlot checked fan.radial (.boundary fan.first)
  have source :=
    (EdgeSplit.Interior.incidence_corner checked fan.radial original).trans
      (EdgeSplit.Interior.cornerOfSlot_oldSlot checked fan.radial (.boundary fan.first))
  change fan.radialChecked.corner (.boundary fan.firstSlot) =
    EdgeSplit.Interior.edgeCorner checked fan.radial (checked.corner (.boundary fan.first)) at source
  rw [fan.first_source] at source
  exact source.trans (EdgeSplit.Interior.edgeCorner_previous checked fan.radial fan.reversed)

/-- The second original outer side is carried into the actual later child of the opposite radial face. -/
public theorem second_image :
    fan.radialChecked.corner (.boundary fan.secondSlot) =
      ⟨EdgeSplit.Interior.childFace checked fan.radial (EdgeSplit.Interior.childPosition (!fan.reversed) 1), 1⟩ := by
  let original := EdgeSplit.Interior.oldSlot checked fan.radial (.boundary fan.second)
  have source :=
    (EdgeSplit.Interior.incidence_corner checked fan.radial original).trans
      (EdgeSplit.Interior.cornerOfSlot_oldSlot checked fan.radial (.boundary fan.second))
  change fan.radialChecked.corner (.boundary fan.secondSlot) =
    EdgeSplit.Interior.edgeCorner checked fan.radial (checked.corner (.boundary fan.second)) at source
  rw [fan.second_source] at source
  exact source.trans (EdgeSplit.Interior.edgeCorner_next checked fan.radial (!fan.reversed))

/-- The two boundary splits act on distinct retained face occurrences after the radial split. -/
private theorem independent :
    (fan.radialChecked.corner (.boundary fan.secondSlot)).face ≠
      (fan.radialChecked.corner (.boundary fan.firstSlot)).face := by
  rw [fan.first_image, fan.second_image]
  intro equal
  have indices := congrArg Fin.val equal
  cases direction : fan.reversed
  · rw [direction] at indices
    change (3 : Nat) = 0 at indices
    exact (by decide +kernel : (3 : Nat) ≠ 0) indices
  · rw [direction] at indices
    change (1 : Nat) = 2 at indices
    exact (by decide +kernel : (1 : Nat) ≠ 2) indices

/-- The second boundary corner follows the exact old-face route through the first boundary split. -/
public theorem final_image :
    (fan.middleChecked.corner (.boundary fan.finalSlot)).face =
      EdgeSplit.oldFace (fan.radialChecked.corner (.boundary fan.firstSlot)).face
        (fan.radialChecked.corner (.boundary fan.secondSlot)).face := by
  have different : fan.secondSlot ≠ fan.firstSlot := fun equal => fan.independent
    (congrArg (fun slot => (fan.radialChecked.corner (.boundary slot)).face) equal)
  have source : EdgeSplit.oldSlot fan.radialChecked fan.firstSlot (.boundary fan.secondSlot) =
      .boundary fan.finalSlot := by
    unfold EdgeSplit.oldSlot
    dsimp only
    exact dite_eq_right different
  have route :=
    (EdgeSplit.incidence_corner fan.radialChecked fan.firstSlot
      (EdgeSplit.oldSlot fan.radialChecked fan.firstSlot (.boundary fan.secondSlot))).trans
        (EdgeSplit.cornerOfSlot_oldSlot fan.radialChecked fan.firstSlot (.boundary fan.secondSlot))
  rw [source] at route
  rw [route]
  unfold EdgeSplit.edgeCorner
  dsimp only
  rw [dite_eq_right fan.independent]
  rfl

/-- The exact new index of an unrelated original face follows all three original occurrence maps. -/
public def retainedFace (face : Fin (faces + 1)) : Fin (faces + 5) :=
  let first := (fan.radialChecked.corner (.boundary fan.firstSlot)).face
  let last := (fan.middleChecked.corner (.boundary fan.finalSlot)).face
  EdgeSplit.oldFace last (EdgeSplit.oldFace first (EdgeSplit.Interior.oldFace checked fan.radial face))

/-- Every original face outside the two changed fan triangles retains all three indexed vertices. -/
public theorem retained_face (face : Fin (faces + 1))
    (before : face ≠ (checked.corner (.interior fan.radial false)).face)
    (after : face ≠ (checked.corner (.interior fan.radial true)).face) :
    fan.triangulation.faces (fan.retainedFace face) =
      ((((owner.faces face).map oldVertex).map oldVertex).map oldVertex) := by
  let i := EdgeSplit.Interior.oldFace checked fan.radial face
  let a := fan.radialChecked.corner (.boundary fan.firstSlot)
  let b := fan.radialChecked.corner (.boundary fan.secondSlot)
  let c := fan.middleChecked.corner (.boundary fan.finalSlot)
  have later := EdgeSplit.Interior.oldFace_not_child checked fan.radial face before after
  have notFirst : i ≠ a.face := by
    intro same
    apply later
    change i.val < 4
    rw [same]
    change (fan.radialChecked.corner (.boundary fan.firstSlot)).face.val < 4
    rw [fan.first_image]
    exact (EdgeSplit.Interior.childPosition fan.reversed 0).isLt
  have notSecond : i ≠ b.face := by
    intro same
    apply later
    change i.val < 4
    rw [same]
    change (fan.radialChecked.corner (.boundary fan.secondSlot)).face.val < 4
    rw [fan.second_image]
    exact (EdgeSplit.Interior.childPosition (!fan.reversed) 1).isLt
  have final : EdgeSplit.oldFace a.face i ≠ c.face := by
    intro same
    change EdgeSplit.oldFace a.face i =
      (fan.middleChecked.corner (.boundary fan.finalSlot)).face at same
    rw [fan.final_image] at same
    have original := congrArg (EdgeSplit.originalFace a.face) same
    rw [EdgeSplit.originalFace_oldFace, EdgeSplit.originalFace_oldFace] at original
    exact notSecond original
  have old := EdgeSplit.Interior.oldFace_readback checked fan.radial face before after
  have one := EdgeSplit.oldFace_readback a i notFirst
  have two := EdgeSplit.oldFace_readback c (EdgeSplit.oldFace a.face i) final
  exact two.trans (congrArg (fun item => item.map oldVertex)
    (one.trans (congrArg (fun item => item.map oldVertex) old)))

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactArc.PivotCut.KeptWall.Fan
