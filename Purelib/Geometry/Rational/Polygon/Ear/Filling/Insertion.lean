module

public import Purelib.Geometry.Rational.Polygon.Ear.Filling.InsertionSite
public import Purelib.Topology.Surface.Triangulation.Insertion
import Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior
import Purelib.Topology.Surface.Triangulation.Incidence.Permutation
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field

/-! # Boundary-preserving insertion in a retained ear filling -/

namespace Purelib.Geometry.Rational.Polygon.Ear.Filling.Certificate

open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Geometry.Rational.Affine
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Triangulation
open Purelib.Topology.Surface.Triangulation renaming Corner → MeshCorner

variable {coordinates : Fin vertexCount → Canonical}
  {vertices : Vec (Fin vertexCount) (remaining + 3)}

/-- A repeated first vertex has zero signed area. -/
private theorem determinant_repeated (first last : Canonical) : Triangle.determinant first first last = 0 := by
  have difference (value : Fraction.Rational) : value - value = 0 :=
    (Fraction.Arithmetic.sub_eq_add_neg_direct value value).trans
      ((Fraction.Field.add_comm value (-value)).trans (Fraction.Field.neg_add_cancel value))
  have real := (congrArg (fun value => value * (last.im - first.im)) (difference first.re)).trans
    (Fraction.Field.zero_mul_direct _)
  have imaginary := (congrArg (fun value => value * (last.re - first.re)) (difference first.im)).trans
    (Fraction.Field.zero_mul_direct _)
  exact (congrArg₂ (· - ·) real imaginary).trans (difference 0)

/-- A positive affine triangle has three distinct original vertex labels. -/
private theorem distinctFaces (filled : Certificate coordinates vertices) : MeshCorner.DistinctFaces filled.val := by
  intro position
  let face := filled.val.faces position
  let first := coordinates face.first
  let second := coordinates face.second
  let third := coordinates face.third
  have positive : 0 < Triangle.determinant first second third := filled.property.2 position
  have first_ne : first ≠ second := by
    intro same
    exact (ne_of_gt positive) ((congrArg (fun value => Triangle.determinant value second third) same).trans
      (determinant_repeated second third))
  have second_ne : second ≠ third := by
    intro same
    exact (ne_of_gt positive) ((congrArg (Triangle.determinant first second) same.symm).trans
      ((Triangle.determinant_rotate second second first).trans (determinant_repeated second first)))
  have third_ne : third ≠ first := by
    intro same
    exact (ne_of_gt positive) ((congrArg (Triangle.determinant first second) same).trans
      ((Triangle.determinant_rotate first second first).symm.trans (determinant_repeated first second)))
  exact ⟨fun same => first_ne (congrArg coordinates same),
    fun same => second_ne (congrArg coordinates same), fun same => third_ne (congrArg coordinates same)⟩

/-- Both indexed side conventions read the same directed face occurrence. -/
private theorem corner_side {source count : Nat} (mesh : Triangulation source count) (face : Fin count)
    (side : Fin 3) : (⟨face, side⟩ : MeshCorner mesh).edge = (mesh.faces face).edge side := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => nomatch empty))) side <;> rfl

/-- Preserve the old parameter bank and put the supplied reading at its new final label. -/
@[expose] public def insertionCoordinates (coordinates : Fin vertexCount → Canonical) (query : Canonical)
    (index : Fin (vertexCount + 1)) : Canonical :=
  if old : index.val < vertexCount then coordinates ⟨index.val, old⟩ else query

/-- Every old coordinate is kept at its original injected label. -/
public theorem insertionCoordinates_old (coordinates : Fin vertexCount → Canonical) (query : Canonical)
    (vertex : Fin vertexCount) :
    insertionCoordinates coordinates query (Insertion.oldVertex vertex) = coordinates vertex :=
  dite_eq_left vertex.isLt

/-- The appended label reads the point inserted in the original face or diagonal. -/
public theorem insertionCoordinates_new (coordinates : Fin vertexCount → Canonical) (query : Canonical) :
    insertionCoordinates coordinates query (Insertion.newVertex vertexCount) = query :=
  dite_eq_right (Nat.lt_irrefl vertexCount)

/-- One appended vertex and its used face in the actual refined mesh, with exact boundary and Euler readbacks. -/
@[expose] public def InsertionResult (source : Triangulation vertexCount (remaining + 1)) :=
  {refined : Triangulation (vertexCount + 1) (remaining + 3) × Fin (remaining + 3) //
    let face := refined.1.faces refined.2
    let inserted := Insertion.newVertex vertexCount
    refined.1.boundary = source.boundary.map (OrientedEdge.map Insertion.oldVertex) ∧
      refined.1.eulerCharacteristic = source.eulerCharacteristic ∧
      (face.first = inserted ∨ face.second = inserted ∨ face.third = inserted)}

/-- Insert at the checked face or split both actual cofaces on the checked internal diagonal.

The original ear mesh supplies all old positions. In the diagonal case
its own occurrence permutation selects the exact internal cell for the
retained original face side. Either refinement preserves the complete
ordered boundary and returns a new child using the appended label.
-/
public def insertAt (filled : Certificate coordinates vertices) (query : Canonical)
    (located : filled.Location query) (site : filled.InsertionSite query located) :
    InsertionResult filled.val := by
  let source := filled.val
  match site with
  | .inl _ => exact ⟨(Insertion.ofFace source located.1, 0), rfl,
      Insertion.euler_preserved source located.1, Or.inr (Or.inr rfl)⟩
  | .inr site =>
    let gluing := Gluing.ofTriangulation source (distinctFaces filled)
    let corner : MeshCorner source := ⟨located.1, site.1⟩
    have absent := site.2.property.2.2.2.2
    have reading := (gluing.property.slot_edge corner).trans (corner_side source located.1 site.1)
    match chosen : gluing.property.slot corner with
    | .boundary index =>
      have same : source.boundary[index.val]'index.isLt = (source.faces located.1).edge site.1 :=
        (congrArg Slot.edge chosen).symm.trans reading
      exact (absent (same ▸ List.getElem_mem index.isLt)).elim
    | .interior index _ =>
      let child := EdgeSplit.Interior.childFace gluing.property index 0
      refine ⟨(EdgeSplit.Interior.ofEdge gluing.property index, child), rfl,
        EdgeSplit.Interior.euler_preserved gluing.property index, Or.inr (Or.inl ?_)⟩
      exact congrArg OrientedTriangle.second (EdgeSplit.Interior.faces_child gluing.property index 0)

/-- The actual inserted mesh together with the original location and its native insertion case. -/
@[expose] public def LocatedInsertion (filled : Certificate coordinates vertices) (query : Canonical) : Type :=
  (located : filled.Location query) ×
    (site : filled.InsertionSite query located) ×
      {mesh : InsertionResult filled.val // mesh = filled.insertAt query located site}

/-- Retain the original affine location and chosen incidence case with their computed refinement. -/
public def insertWithSite (filled : Certificate coordinates vertices) (query : Canonical)
    (located : filled.Location query) (site : filled.InsertionSite query located) :
    filled.LocatedInsertion query :=
  ⟨located, site, filled.insertAt query located site, rfl⟩

end Purelib.Geometry.Rational.Polygon.Ear.Filling.Certificate
