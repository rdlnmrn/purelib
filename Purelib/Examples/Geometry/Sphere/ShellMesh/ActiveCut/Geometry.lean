module

public import Purelib.Examples.Geometry.Sphere.ShellMesh.ActiveCut
-- Compute the four exact coordinates of the fixed original staircase index.
import Purelib.Geometry.Space.Box.Tetrahedra
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Original tetrahedral coordinates of the spherical cut -/

namespace Purelib.Examples.Geometry.Sphere.ShellMesh.ActiveCut

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space.Sphere (equation environment)
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- The fixed outgoing barycentric mass on the original latitude plane. -/
@[expose] public def mass : Rational := 19 / 20

/-- The original ordered physical vertices of the selected tetrahedron. -/
public theorem vertices_eq (index : Fin 4) : leaf.tetrahedronVertices tetrahedron index =
    Fin.cases ⟨-3, 1 / 2, -1 / 2⟩ (Fin.cases ⟨-1 / 2, 1 / 2, -1 / 2⟩
      (Fin.cases ⟨-1 / 2, 3, -1 / 2⟩ (fun _ => ⟨-1 / 2, 3, 1 / 2⟩))) index := by
  have cases : ∀ index : Fin 4, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide +kernel
  rcases cases index with rfl | rfl | rfl | rfl <;> rfl

/-- The chart's actual point in the four original tetrahedral coordinates. -/
@[expose] public def barycentric (edge time : Rational) (edgeWithin : 0 ≤ edge ∧ edge ≤ 1)
    (timeWithin : 0 ≤ time ∧ time ≤ 1) : Barycentric :=
  Barycentric.slicePoint mass edge time (by decide +kernel) edgeWithin timeWithin

/-- The chart has the stated ambient point in the original tetrahedron at every pair of unit clocks. -/
public theorem barycentric_position (edge time : Rational) (edgeWithin : 0 ≤ edge ∧ edge ≤ 1)
    (timeWithin : 0 ≤ time ∧ time ≤ 1) :
    (barycentric edge time edgeWithin timeWithin).position (leaf.tetrahedronVertices tetrahedron) =
      point edge time := by
  apply Vector3.ext
  · change (barycentric edge time edgeWithin timeWithin).affine
      (fun index => (leaf.tetrahedronVertices tetrahedron index).t) = coordinate
    unfold barycentric
    rw [Barycentric.slicePoint_affine, vertices_eq, vertices_eq, vertices_eq, vertices_eq]
    change (1 - mass) * (-3) + mass * (-1 / 2) +
      (mass * (-1 / 2 - (-1 / 2)) + mass * (-1 / 2 - (-1 / 2)) * edge) * time = coordinate
    have base : (1 - mass) * (-3) + mass * (-1 / 2) = coordinate := by decide +kernel
    rw [base]
    ring1
  · change (barycentric edge time edgeWithin timeWithin).affine
      (fun index => (leaf.tetrahedronVertices tetrahedron index).r) = 1 / 2 + (19 / 8) * time
    unfold barycentric
    rw [Barycentric.slicePoint_affine, vertices_eq, vertices_eq, vertices_eq, vertices_eq]
    change (1 - mass) * (1 / 2) + mass * (1 / 2) + (mass * (3 - 1 / 2) + mass * (3 - 3) * edge) * time = _
    have base : (1 - mass) * (1 / 2) + mass * (1 / 2) = 1 / 2 := by ring1
    have rise : mass * (3 - 1 / 2) = 19 / 8 := by decide +kernel
    rw [base, rise]
    ring1
  · change (barycentric edge time edgeWithin timeWithin).affine
      (fun index => (leaf.tetrahedronVertices tetrahedron index).s) = -1 / 2 + (19 / 20) * edge * time
    unfold barycentric
    rw [Barycentric.slicePoint_affine, vertices_eq, vertices_eq, vertices_eq, vertices_eq]
    change (1 - mass) * (-1 / 2) + mass * (-1 / 2) +
      (mass * (-1 / 2 - (-1 / 2)) + mass * (1 / 2 - (-1 / 2)) * edge) * time = _
    have base : (1 - mass) * (-1 / 2) + mass * (-1 / 2) = -1 / 2 := by ring1
    have rise : mass * (1 / 2 - (-1 / 2)) = 19 / 20 := by decide +kernel
    rw [base, rise]
    ring1

/-- The two end rays lie on the two original tetrahedral faces through the cut apex. -/
public theorem endpoints_on_faces (time : Rational) (within : 0 ≤ time ∧ time ≤ 1) :
    (barycentric 0 time (by decide +kernel) within).weight 3 = 0 ∧
      (barycentric 1 time (by decide +kernel) within).weight 2 = 0 := by
  constructor
  · change mass * time * 0 = 0
    rw [mul_zero]
  · change mass * time * (1 - 1) = 0
    rw [sub_self, mul_zero]

/-- Membership in the original latitude plane fixes the original first barycentric weight. -/
public theorem latitude_weight (original : Barycentric)
    (onCut : (original.position (leaf.tetrahedronVertices tetrahedron)).t = coordinate) :
    original.weight 0 = 1 - mass := by
  let first : Rational := -3
  let last : Rational := -1 / 2
  have values (index : Fin 4) : (leaf.tetrahedronVertices tetrahedron index).t =
      Fin.cases first (fun _ => last) index := by
    rw [vertices_eq]
    have cases : ∀ index : Fin 4, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide +kernel
    rcases cases index with rfl | rfl | rfl | rfl <;> rfl
  have scaled : original.weight 0 * first + (1 - original.weight 0) * last = coordinate := by
    refine (Barycentric.affine_first original first last).symm.trans ?_
    exact (sumFin_congr (fun index => congrArg (fun value => original.weight index * value) (values index).symm))
      |>.trans onCut
  have distinct : first - last ≠ 0 := by decide +kernel
  apply Purelib.Data.Rat.Fraction.Field.mul_right_cancel_of_ne distinct
  calc
    _ = original.weight 0 * first + (1 - original.weight 0) * last - last := by ring1
    _ = coordinate - last := by rw [scaled]
    _ = _ := by decide +kernel

/-- Read the exact original radial coordinates of any nonapex point on the selected plane. -/
public def readCoordinates (original : Barycentric)
    (onCut : (original.position (leaf.tetrahedronVertices tetrahedron)).t = coordinate)
    (offApex : 0 < original.weight 2 + original.weight 3) : Barycentric.SliceCoordinates original mass :=
  original.sliceCoordinates mass (by decide +kernel) (latitude_weight original onCut) offApex

/-- Coordinate recovery returns exactly the same original spatial point. -/
public theorem readCoordinates_position (original : Barycentric)
    (onCut : (original.position (leaf.tetrahedronVertices tetrahedron)).t = coordinate)
    (offApex : 0 < original.weight 2 + original.weight 3) :
    let coordinates := readCoordinates original onCut offApex
    point coordinates.edge coordinates.time = original.position (leaf.tetrahedronVertices tetrahedron) := by
  let coordinates := readCoordinates original onCut offApex
  change point coordinates.edge coordinates.time = original.position (leaf.tetrahedronVertices tetrahedron)
  rw [← barycentric_position coordinates.edge coordinates.time coordinates.edgeWithin coordinates.timeWithin]
  exact Barycentric.position_of_weights (barycentric coordinates.edge coordinates.time
    coordinates.edgeWithin coordinates.timeWithin) original _ coordinates.weights_eq

/-- The only point with zero outer mass is the strictly negative original cut apex. -/
private theorem offApex_of_level (original : Barycentric)
    (onCut : (original.position (leaf.tetrahedronVertices tetrahedron)).t = coordinate)
    (away : equation.eval (environment (original.position (leaf.tetrahedronVertices tetrahedron))) ≠ -7 / 64) :
    0 < original.weight 2 + original.weight 3 := by
  by_cases positive : 0 < original.weight 2 + original.weight 3
  · exact positive
  have atMostZero := le_of_not_gt positive
  have firstBound := Arithmetic.add_le_add_direct (le_refl (original.weight 2)) (original.nonnegative 3)
  have lastBound := Arithmetic.add_le_add_direct (original.nonnegative 2) (le_refl (original.weight 3))
  rw [add_zero] at firstBound
  rw [zero_add] at lastBound
  have firstZero := Basic.le_antisymm _ _ (firstBound.trans atMostZero) (original.nonnegative 2)
  have lastZero := Basic.le_antisymm _ _ (lastBound.trans atMostZero) (original.nonnegative 3)
  have firstWeight := latitude_weight original onCut
  have total := original.total
  repeat rw [sumFin_succ] at total
  change original.weight 0 + (original.weight 1 + (original.weight 2 + (original.weight 3 + 0))) = 1 at total
  rw [firstWeight, firstZero, lastZero, add_zero, add_zero, add_zero] at total
  have secondWeight : original.weight 1 = mass := by
    calc
      _ = ((1 - mass) + original.weight 1) - (1 - mass) := by ring1
      _ = _ := by rw [total]; ring1
  let apex := barycentric 0 0 (by decide +kernel) (by decide +kernel)
  have same (slot : Fin 4) : original.weight slot = apex.weight slot := by
    have indices : ∀ index : Fin 4, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide +kernel
    rcases indices slot with rfl | rfl | rfl | rfl
    · exact firstWeight
    · exact secondWeight.trans (by decide +kernel)
    · exact firstZero.trans (by decide +kernel)
    · exact lastZero.trans (by decide +kernel)
  have physical : original.position (leaf.tetrahedronVertices tetrahedron) =
      apex.position (leaf.tetrahedronVertices tetrahedron) :=
    Barycentric.position_of_weights original apex _ same
  have levelAtApex : equation.eval (environment (apex.position (leaf.tetrahedronVertices tetrahedron))) = -7 / 64 := by
    have position := barycentric_position 0 0 (by decide +kernel) (by decide +kernel)
    change apex.position (leaf.tetrahedronVertices tetrahedron) = point 0 0 at position
    rw [position]
    exact level_zero 0
  exact (away ((congrArg (fun position => equation.eval (environment position)) physical).trans levelAtApex)).elim

/-- Every original rational zero in this tetrahedron on the cut has the stated radial crossing parameters. -/
public def readZero (original : Barycentric)
    (onCut : (original.position (leaf.tetrahedronVertices tetrahedron)).t = coordinate)
    (zero : equation.eval (environment (original.position (leaf.tetrahedronVertices tetrahedron))) = 0) :
    { coordinates : Barycentric.SliceCoordinates original mass // level coordinates.edge coordinates.time = 0 } := by
  have offApex := offApex_of_level original onCut (fun impossible =>
    (by decide +kernel : (0 : Rational) ≠ -7 / 64) (zero.symm.trans impossible))
  let coordinates := readCoordinates original onCut offApex
  have physical := readCoordinates_position original onCut offApex
  exact ⟨coordinates, (congrArg (fun position => equation.eval (environment position)) physical).trans zero⟩

end Purelib.Examples.Geometry.Sphere.ShellMesh.ActiveCut
