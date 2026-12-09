module

public import Purelib.Curves.Superelliptic.Branches.Attachment.Coordinates
import Purelib.RootIsolation.Power.MeshCoords.Images
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.Images.Readback
import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces
open
  Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing
open Purelib.Topology.Surface.Boundary.BoundaryCaps

/-! Final attachment images read the same saved ordinary or cap query at
its original decoded family occurrence. Both branches retain their own
base and curve programs; no ordinary or cap producer is replayed. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Approximation.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame.Preparation
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Boundary
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon
open Collar.SeparatedBalancedPreparation

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}

public section

namespace LiftedMeshes.VertexPreparation.Collars.Caps

variable {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Fraction.Rational}
  {saved : realized.Collars start requested} {fine : saved.Refinement}

namespace QueryAt

universe u v w

/-- Produce a property of the same retained indexed image reader at either saved family occurrence. -/
private def image_property {α β : Type u} {Payload : Sum α β → Type v}
    (read : (position : Sum α β) → Payload position → CoherentNamed × CoherentNamed)
    (property : CoherentNamed × CoherentNamed → Sort w)
    (left : (index : α) → (actual : Payload (.inl index)) → property (read (.inl index) actual))
    (right : (index : β) → (actual : Payload (.inr index)) → property (read (.inr index) actual)) :
    (position : Sum α β) → (actual : Payload position) → property (read position actual) :=
  Sum.rec (α := α) (β := β)
    (motive := fun position => (actual : Payload position) → property (read position actual))
    left right

/-- Read both original image channels of the actual saved final face query. -/
def image
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    {selected remaining : List (List (Stokes.OrientedEdge fineRealized.vertices.count))}
    (caps : Caps saved fine fineRealized) (coordinates : fine.2.val.Coordinates)
    (assembly : Vertices.Meshes.Incidence fineRealized.meshes)
    (family : Attachment.FamilyPreparation assembly.triangulation
      (Fin.castAdd caps.counts.total) selected remaining caps.counts.count (rowTriangles fineRealized caps))
    {position : Sum (Fin assembly.count) (Fin.Family.Coordinate caps.counts.count family.sizes)}
    {outer inner : Fraction.Rational}
    {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    (query : QueryAt fineRealized caps coordinates assembly family position outer inner outerUnit innerUnit) :
    CoherentNamed × CoherentNamed :=
  Sum.rec (α := Fin assembly.count) (β := Fin.Family.Coordinate caps.counts.count family.sizes)
    (motive := fun actual =>
      QueryAt fineRealized caps coordinates assembly family actual outer inner outerUnit innerUnit →
        CoherentNamed × CoherentNamed)
    (fun (original : Fin assembly.count)
      (actual : QueryAt fineRealized caps coordinates assembly family (.inl original)
        outer inner outerUnit innerUnit) =>
      Region.Budget.Mesh.Coordinates.FaceQuery.image actual.down)
    (fun (capPosition : Fin.Family.Coordinate caps.counts.count family.sizes)
      (actual : QueryAt fineRealized caps coordinates assembly family (.inr capPosition)
        outer inner outerUnit innerUnit) =>
      let hole := Fin.cast caps.counts.count_eq capPosition.1
      let row := saved.2.2.get hole
      Collar.SeparatedBalancedPreparation.FaceQuery.image row.geometry (caps.get hole) actual)
    position query

/-- Reading a cap decoded query directly returns its saved collar-cap image programs. -/
theorem image_inr
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    {selected remaining : List (List (Stokes.OrientedEdge fineRealized.vertices.count))}
    (caps : Caps saved fine fineRealized) (coordinates : fine.2.val.Coordinates)
    (assembly : Vertices.Meshes.Incidence fineRealized.meshes)
    (family : Attachment.FamilyPreparation assembly.triangulation
      (Fin.castAdd caps.counts.total) selected remaining caps.counts.count (rowTriangles fineRealized caps))
    {capPosition : Fin.Family.Coordinate caps.counts.count family.sizes}
    {outer inner : Fraction.Rational}
    {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    (query : QueryAt fineRealized caps coordinates assembly family (.inr capPosition)
      outer inner outerUnit innerUnit) :
    let hole := Fin.cast caps.counts.count_eq capPosition.1
    let row := saved.2.2.get hole
    image fineRealized caps coordinates assembly family query =
      Collar.SeparatedBalancedPreparation.FaceQuery.image row.geometry (caps.get hole) query := by
  rfl

/-- Reading an ordinary decoded query directly returns its saved base and curve channel programs. -/
theorem image_inl
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    {selected remaining : List (List (Stokes.OrientedEdge fineRealized.vertices.count))}
    (caps : Caps saved fine fineRealized) (coordinates : fine.2.val.Coordinates)
    (assembly : Vertices.Meshes.Incidence fineRealized.meshes)
    (family : Attachment.FamilyPreparation assembly.triangulation
      (Fin.castAdd caps.counts.total) selected remaining caps.counts.count (rowTriangles fineRealized caps))
    {original : Fin assembly.count} {outer inner : Fraction.Rational}
    {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    (query : QueryAt fineRealized caps coordinates assembly family (.inl original) outer inner outerUnit innerUnit) :
    image fineRealized caps coordinates assembly family query =
      (CoherentNamed.ofApproximation query.down.get.input.toApproximation,
        CoherentNamed.ofApproximation query.down.get.geometric.toApproximation) :=
  Region.Budget.Mesh.Coordinates.FaceQuery.image_eq query.down

/-- The exact complete curve-comparison function of the same saved final face queries.

The original position, clocks, unit bounds and actual query retain their
binder modes and order. This exposed Type2 view returns the original
operational comparison data at the same two named image channels.
-/
@[expose] def ImageEquation
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    {selected remaining : List (List (Stokes.OrientedEdge fineRealized.vertices.count))}
    (caps : Caps saved fine fineRealized) (coordinates : fine.2.val.Coordinates)
    (assembly : Vertices.Meshes.Incidence fineRealized.meshes)
    (family : Attachment.FamilyPreparation assembly.triangulation
      (Fin.castAdd caps.counts.total) selected remaining caps.counts.count (rowTriangles fineRealized caps))
    : Type 2 :=
  ∀ {position : Sum (Fin assembly.count) (Fin.Family.Coordinate caps.counts.count family.sizes)}
    {outer inner : Fraction.Rational}
    {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    (query : QueryAt fineRealized caps coordinates assembly family position outer inner outerUnit innerUnit),
    NamedEquivalent (Name.Coherent.Power.positivePower
      (image fineRealized caps coordinates assembly family query).2 (sheets - 1)).name
      (Horner.polynomialEval curve.polynomial
        (image fineRealized caps coordinates assembly family query).1).name

/-- Both channels of the same actual final face query satisfy the original superelliptic equation. -/
def image_equation
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    {selected remaining : List (List (Stokes.OrientedEdge fineRealized.vertices.count))}
    (caps : Caps saved fine fineRealized) (coordinates : fine.2.val.Coordinates)
    (assembly : Vertices.Meshes.Incidence fineRealized.meshes)
    (family : Attachment.FamilyPreparation assembly.triangulation
      (Fin.castAdd caps.counts.total) selected remaining caps.counts.count (rowTriangles fineRealized caps))
    : ImageEquation fineRealized caps coordinates assembly family := by
  intro position outer inner outerUnit innerUnit query
  exact image_property (α := Fin assembly.count)
    (β := Fin.Family.Coordinate caps.counts.count family.sizes)
    (Payload := fun actual =>
      QueryAt fineRealized caps coordinates assembly family actual outer inner outerUnit innerUnit)
    (fun (position : Sum (Fin assembly.count) (Fin.Family.Coordinate caps.counts.count family.sizes))
      (actual : QueryAt fineRealized caps coordinates assembly family position outer inner outerUnit innerUnit) =>
      image fineRealized caps coordinates assembly family (position := position)
        (outer := outer) (inner := inner) (outerUnit := outerUnit) (innerUnit := innerUnit) actual)
    (fun pair => NamedEquivalent (Name.Coherent.Power.positivePower pair.2 (sheets - 1)).name
      (Horner.polynomialEval curve.polynomial pair.1).name)
    (fun (original : Fin assembly.count)
      (actual : QueryAt fineRealized caps coordinates assembly family (.inl original)
        outer inner outerUnit innerUnit) =>
      Region.Budget.Mesh.Coordinates.FaceQuery.image_equation actual.down)
    (fun (capPosition : Fin.Family.Coordinate caps.counts.count family.sizes)
      (actual : QueryAt fineRealized caps coordinates assembly family (.inr capPosition)
        outer inner outerUnit innerUnit) =>
      let hole := Fin.cast caps.counts.count_eq capPosition.1
      let row := saved.2.2.get hole
      Collar.SeparatedBalancedPreparation.FaceQuery.image_equation row.geometry (caps.get hole) actual)
    position query

end QueryAt

namespace FaceQuery

/-- Read the paired image at the retained final decoder position without decoding or preparing again. -/
def image
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    {selected remaining : List (List (Stokes.OrientedEdge fineRealized.vertices.count))}
    (caps : Caps saved fine fineRealized) (coordinates : fine.2.val.Coordinates)
    (assembly : Vertices.Meshes.Incidence fineRealized.meshes)
    (family : Attachment.FamilyPreparation assembly.triangulation
      (Fin.castAdd caps.counts.total) selected remaining caps.counts.count (rowTriangles fineRealized caps))
    {index : Fin family.attachment.triangles.length} {outer inner : Fraction.Rational}
    {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    (query : FaceQuery fineRealized caps coordinates assembly family index outer inner outerUnit innerUnit) :
    CoherentNamed × CoherentNamed := QueryAt.image fineRealized caps coordinates assembly family query.2

/-- Reading the paired image of a final face query delegates directly to its decoded query. -/
theorem image_eq
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    {selected remaining : List (List (Stokes.OrientedEdge fineRealized.vertices.count))}
    (caps : Caps saved fine fineRealized) (coordinates : fine.2.val.Coordinates)
    (assembly : Vertices.Meshes.Incidence fineRealized.meshes)
    (family : Attachment.FamilyPreparation assembly.triangulation
      (Fin.castAdd caps.counts.total) selected remaining caps.counts.count (rowTriangles fineRealized caps))
    {index : Fin family.attachment.triangles.length} {outer inner : Fraction.Rational}
    {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    (query : FaceQuery fineRealized caps coordinates assembly family index outer inner outerUnit innerUnit) :
    image fineRealized caps coordinates assembly family query =
      QueryAt.image fineRealized caps coordinates assembly family query.2 := by
  rfl

/-- Read the named curve equation of the same saved final face image. -/
def image_equation
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    {selected remaining : List (List (Stokes.OrientedEdge fineRealized.vertices.count))}
    (caps : Caps saved fine fineRealized) (coordinates : fine.2.val.Coordinates)
    (assembly : Vertices.Meshes.Incidence fineRealized.meshes)
    (family : Attachment.FamilyPreparation assembly.triangulation
      (Fin.castAdd caps.counts.total) selected remaining caps.counts.count (rowTriangles fineRealized caps))
    {index : Fin family.attachment.triangles.length} {outer inner : Fraction.Rational}
    {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    (query : FaceQuery fineRealized caps coordinates assembly family index outer inner outerUnit innerUnit) :
    NamedEquivalent (Name.Coherent.Power.positivePower
      (image fineRealized caps coordinates assembly family query).2 (sheets - 1)).name
      (Horner.polynomialEval curve.polynomial
        (image fineRealized caps coordinates assembly family query).1).name :=
  QueryAt.image_equation fineRealized caps coordinates assembly family query.2

/-- Read the same saved cap branch at its original final family occurrence.

The saved final position identity and original decode-capIndex law only
transport its type. No family decoder, coordinate or image producer runs.
-/
def cap
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    {selected remaining : List (List (Stokes.OrientedEdge fineRealized.vertices.count))}
    (caps : Caps saved fine fineRealized) (coordinates : fine.2.val.Coordinates)
    (assembly : Vertices.Meshes.Incidence fineRealized.meshes)
    (family : Attachment.FamilyPreparation assembly.triangulation
      (Fin.castAdd caps.counts.total) selected remaining caps.counts.count (rowTriangles fineRealized caps))
    (row : Fin caps.counts.count) (native : Fin (family.sizes row.val))
    (outer inner : Fraction.Rational) (outerUnit : 0 ≤ outer ∧ outer ≤ 1)
    (innerUnit : 0 ≤ inner ∧ inner ≤ 1)
    (query : FaceQuery fineRealized caps coordinates assembly family
      (Attachment.FamilyPreparation.capIndex assembly.count caps.counts.count family row native)
      outer inner outerUnit innerUnit) :
    QueryAt fineRealized caps coordinates assembly family (.inr ⟨row, native⟩)
      outer inner outerUnit innerUnit :=
  let same := query.1.property.trans
    (Attachment.FamilyPreparation.decode_capIndex assembly.count caps.counts.count family row native)
  Eq.mp (congrArg (fun position =>
    QueryAt fineRealized caps coordinates assembly family position outer inner outerUnit innerUnit) same) query.2

/-- Reading the same saved cap branch preserves both actual final image programs. -/
theorem cap_image
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    {selected remaining : List (List (Stokes.OrientedEdge fineRealized.vertices.count))}
    (caps : Caps saved fine fineRealized) (coordinates : fine.2.val.Coordinates)
    (assembly : Vertices.Meshes.Incidence fineRealized.meshes)
    (family : Attachment.FamilyPreparation assembly.triangulation
      (Fin.castAdd caps.counts.total) selected remaining caps.counts.count (rowTriangles fineRealized caps))
    (row : Fin caps.counts.count) (native : Fin (family.sizes row.val))
    (outer inner : Fraction.Rational) (outerUnit : 0 ≤ outer ∧ outer ≤ 1)
    (innerUnit : 0 ≤ inner ∧ inner ≤ 1)
    (query : FaceQuery fineRealized caps coordinates assembly family
      (Attachment.FamilyPreparation.capIndex assembly.count caps.counts.count family row native)
      outer inner outerUnit innerUnit) :
    image fineRealized caps coordinates assembly family query =
      QueryAt.image fineRealized caps coordinates assembly family
        (cap fineRealized caps coordinates assembly family row native outer inner outerUnit innerUnit query) := by
  have transported : ∀ {first last : Sum (Fin assembly.count)
      (Fin.Family.Coordinate caps.counts.count family.sizes)} (same : first = last)
      (actual : QueryAt fineRealized caps coordinates assembly family first outer inner outerUnit innerUnit),
      QueryAt.image fineRealized caps coordinates assembly family
          (Eq.mp (congrArg (fun position =>
            QueryAt fineRealized caps coordinates assembly family position outer inner outerUnit innerUnit)
              same) actual) = QueryAt.image fineRealized caps coordinates assembly family actual := by
    intro first last same actual
    cases same
    rfl
  exact (transported (query.1.property.trans
    (Attachment.FamilyPreparation.decode_capIndex assembly.count caps.counts.count family row native))
      query.2).symm

end FaceQuery

end LiftedMeshes.VertexPreparation.Collars.Caps

end

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
