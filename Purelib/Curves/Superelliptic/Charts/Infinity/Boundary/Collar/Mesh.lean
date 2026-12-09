module

public import Purelib.Curves.Superelliptic.Charts.Infinity.Boundary.Collar
public import Purelib.Curves.Superelliptic.Charts.Infinity.Boundary.Cap
public import Purelib.Geometry.Rational.Box.Square.Collar.Mesh
public import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Map
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Tactic.QuotientFreeOmega

/-!
# Infinity cap and annulus meshes with original affine seam programs

The same retained infinity bank maps every mesh vertex and every complete
annular face edge. Its eight internal seams retain their actual paired
face-side occurrences. Reversed parameterization identifies their entire
incoming streams, allowing both occurrences to reuse one original unit
cache and division certificate while comparing both affine channels.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.Boundary.Collar

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Polynomial.Approximation.Gaussian.Evaluation

variable {sheets : Nat} {curve : Curve sheets} {sheet : Fin sheets} {boundary : Boundary curve sheet}

/-- The annular mesh retaining the original inner boundary and larger outer boundary. -/
@[expose] def mesh (collar : Collar boundary) : Stokes.Triangulation 8 8 := collar.geometry.mesh

/-- The actual filled mesh retaining the original cap triangles and all eight annular faces. -/
@[expose] def filledMesh (collar : Collar boundary) : Stokes.Triangulation 8 10 := collar.geometry.filledMesh

/-- The actual inner and outer parameter vertices in the same retained eight-vertex bank. -/
@[expose] def vertex (collar : Collar boundary) (index : Fin 8) : Gaussian.Basic.Canonical :=
  collar.geometry.vertex index

/-- Each embedded inner vertex is the same original cap corner, with its original radius. -/
theorem vertex_inner (collar : Collar boundary) (index : Fin 4) :
    collar.vertex (Box.Square.Collar.innerIndex index) = boundary.vertex index :=
  (collar.geometry.vertex_inner index).trans (congrArg (fun radius => Box.Square.corner radius index) collar.property.1)

/-- Each embedded outer vertex is the same original larger-boundary corner. -/
theorem vertex_outer (collar : Collar boundary) (index : Fin 4) :
    collar.vertex (Box.Square.Collar.outerIndex index) = collar.outerBoundary.vertex index :=
  collar.geometry.vertex_outer index

/-- Every original mesh vertex belongs to the retained bank shared with the cap. -/
theorem vertex_bank_inside (collar : Collar boundary) (index : Fin 8) :
    boundary.bank.box.Contains (collar.vertex index) :=
  collar.outerBoundary.refines_bank.contains (collar.geometry.vertex_inside index)

/-- The actual original unit coordinate at each retained cap or annulus vertex. -/
@[expose] def vertexCoordinate (collar : Collar boundary) (index : Fin 8) :
    boundary.bank.Coordinate (collar.vertex index) (collar.vertex_bank_inside index) :=
  boundary.bank.coordinate (collar.vertex index) (collar.vertex_bank_inside index)

/-- The same original balanced infinity chart at the retained parameter vertex. -/
@[expose] def vertexImage (collar : Collar boundary) (index : Fin 8) :=
  boundary.bank.image (collar.vertex index) (collar.vertex_bank_inside index) (collar.vertexCoordinate index)

/-- Every retained vertex image satisfies its same original balanced infinity equation. -/
def vertex_equation (collar : Collar boundary) (index : Fin 8) :
    NamedEquivalent (Power.positivePower (collar.vertexImage index).2 (sheets - 1)).name
      (Horner.polynomialEval (curve.infinityPolynomial curve.infinityBasePower) (collar.vertexImage index).1).name :=
  boundary.bank.image_equation (collar.vertex index) (collar.vertex_bank_inside index) (collar.vertexCoordinate index)

/-- Embed each original cap face without changing its original bounded face index. -/
@[expose] def capFaceIndex (index : Fin 2) : Fin 10 := ⟨index.val, Nat.lt_trans index.isLt (by decide)⟩

/-- The filled mesh retains the original cap's same two triangle records under their explicit vertex embedding. -/
theorem filledMesh_cap (collar : Collar boundary) (index : Fin 2) :
    collar.filledMesh.faces (capFaceIndex index) =
      VertexSewing.OrientedTriangle.map Box.Square.Collar.innerIndex (boundary.face index) := by
  by_cases zero : index.val = 0
  · have same : index = 0 := Fin.ext zero
    subst index
    rfl
  have same : index = 1 := Fin.ext (by have bounded := index.isLt; omega0)
  subst index
  rfl

/-- Filling the cap against the actual annular inner cycle leaves precisely the retained outer boundary. -/
theorem filledMesh_boundary (collar : Collar boundary) : collar.filledMesh.boundary =
    [⟨4, 5⟩, ⟨5, 6⟩, ⟨6, 7⟩, ⟨7, 4⟩] := collar.geometry.filledMesh_boundary

/-- The actual parameter stream on one retained face-edge occurrence. -/
@[expose] def edgeInput (collar : Collar boundary) (face : Fin 8) (side : Fin 3) (parameter : Fraction.Rational) :
    GeometricApproximation :=
  GeometricApproximation.exact (collar.geometry.edgePoint (collar.geometry.faceEdge face side) parameter)

/-- The original unit cache and division certificate on the whole retained face-edge parameterization. -/
@[expose] def EdgePreparation (collar : Collar boundary) (face : Fin 8) (side : Fin 3)
    (parameter : Fraction.Rational) (inside : 0 ≤ parameter ∧ parameter ≤ 1) : Type 1 :=
  Prepared collar (Box.Square.Collar.faceStrip face) (collar.edgeInput face side parameter)
    (fun _ => collar.geometry.faceEdge_point_inside face side inside)

/-- Construct both actual affine edge programs from their original face occurrence and full strip containment. -/
def prepareEdge (collar : Collar boundary) (face : Fin 8) (side : Fin 3)
    (parameter : Fraction.Rational) (inside : 0 ≤ parameter ∧ parameter ≤ 1) :
    EdgePreparation collar face side parameter inside :=
  collar.prepare (Box.Square.Collar.faceStrip face) (collar.edgeInput face side parameter)
    (fun _ => collar.geometry.faceEdge_point_inside face side inside)

/-- Reverse the original unit-interval bounds together with an edge's orientation. -/
theorem reversed_inside {parameter : Fraction.Rational} (inside : 0 ≤ parameter ∧ parameter ≤ 1) :
    0 ≤ 1 - parameter ∧ 1 - parameter ≤ 1 :=
  ⟨Fraction.Order.Arithmetic.sub_nonneg_direct inside.2,
    (Fraction.Order.Arithmetic.sub_le_sub_direct (Fraction.Order.Basic.le_refl (1 : Fraction.Rational)) inside.1)⟩

/-- The original paired face occurrences have equal whole geometric input records at reversed parameters. -/
theorem seam_inputs (collar : Collar boundary) (seam : Fin 8) (parameter : Fraction.Rational) :
    collar.edgeInput (Box.Square.Collar.seamFirst seam).1 (Box.Square.Collar.seamFirst seam).2 parameter =
      collar.edgeInput (Box.Square.Collar.seamSecond seam).1 (Box.Square.Collar.seamSecond seam).2 (1 - parameter) := by
  apply congrArg GeometricApproximation.exact
  have opposite := collar.geometry.seam_opposite seam
  have same := congrArg (fun edge => collar.geometry.edgePoint edge (1 - parameter)) opposite
  exact ((same.trans (collar.geometry.edgePoint_reverse
    (collar.geometry.faceEdge (Box.Square.Collar.seamFirst seam).1
      (Box.Square.Collar.seamFirst seam).2) parameter))).symm

/-- Both original face-edge preparations of an actual seam, with comparisons of their whole affine programs. -/
@[expose] def SeamPreparation (collar : Collar boundary) (seam : Fin 8)
    (parameter : Fraction.Rational) (inside : 0 ≤ parameter ∧ parameter ≤ 1) : Type 1 :=
  (first : EdgePreparation collar (Box.Square.Collar.seamFirst seam).1
    (Box.Square.Collar.seamFirst seam).2 parameter inside) ×
  (second : EdgePreparation collar (Box.Square.Collar.seamSecond seam).1
    (Box.Square.Collar.seamSecond seam).2 (1 - parameter) (reversed_inside inside)) ×
    (NamedEquivalent first.base.name second.base.name × NamedEquivalent first.value.name second.value.name)

/-- Prepare a complete actual affine seam while reusing the first occurrence's original unit cache and apartness.

The original first face-side occurrence builds the one retained unit cache.
Equality of the full reversed input transports that cache and division
certificate to the original second occurrence. Their two actual affine
channels compare through the same retained original infinity owner bank.
-/
def prepareSeam (collar : Collar boundary) (seam : Fin 8) (parameter : Fraction.Rational)
    (inside : 0 ≤ parameter ∧ parameter ≤ 1) : SeamPreparation collar seam parameter inside := by
  let first := collar.prepareEdge (Box.Square.Collar.seamFirst seam).1
    (Box.Square.Collar.seamFirst seam).2 parameter inside
  let secondInput := collar.edgeInput (Box.Square.Collar.seamSecond seam).1
    (Box.Square.Collar.seamSecond seam).2 (1 - parameter)
  have same := collar.seam_inputs seam parameter
  let second : EdgePreparation collar (Box.Square.Collar.seamSecond seam).1
      (Box.Square.Collar.seamSecond seam).2 (1 - parameter) (reversed_inside inside) :=
    first.castInput (Box.Square.Collar.faceStrip (Box.Square.Collar.seamSecond seam).1) secondInput same
      (fun _ => collar.geometry.faceEdge_point_inside (Box.Square.Collar.seamSecond seam).1
        (Box.Square.Collar.seamSecond seam).2 (reversed_inside inside))
  have parameters : Equivalent
      (collar.edgeInput (Box.Square.Collar.seamFirst seam).1
        (Box.Square.Collar.seamFirst seam).2 parameter).toApproximation
      secondInput.toApproximation :=
    Equivalent.of_constant_samples _ _
      (collar.geometry.edgePoint (collar.geometry.faceEdge
        (Box.Square.Collar.seamFirst seam).1 (Box.Square.Collar.seamFirst seam).2) parameter)
      (fun _ => rfl) (fun _ => (congrArg (fun input => input.sample 0) same).symm)
  exact ⟨first, second, first.respects second parameters⟩

/-- The four original cap-boundary edge occurrences in their retained positive cyclic order. -/
@[expose] def capEdge (_collar : Collar boundary) (index : Fin 4) : Stokes.OrientedEdge 4 :=
  if index.val = 0 then ⟨0, 1⟩ else if index.val = 1 then ⟨1, 2⟩ else if index.val = 2 then ⟨2, 3⟩ else ⟨3, 0⟩

/-- The displayed cap-edge occurrences are exactly the original sewn cap's boundary bank. -/
theorem capEdge_boundary (collar : Collar boundary) : boundary.cap.boundary =
    [collar.capEdge 0, collar.capEdge 1, collar.capEdge 2, collar.capEdge 3] := boundary.cap_boundary

/-- The original annular triangle whose middle side is opposite one original cap-boundary occurrence. -/
@[expose] def capAnnulusFace (index : Fin 4) : Fin 8 := ⟨2 * index.val + 1, by have bounded := index.isLt; omega0⟩

/-- The exact geometric input on the original cap-boundary occurrence, retaining its original corner bank. -/
@[expose] def capEdgeInput (collar : Collar boundary) (edge : Fin 4) (parameter : Fraction.Rational) :
    GeometricApproximation :=
  GeometricApproximation.exact (Affine.line (boundary.vertex (collar.capEdge edge).start)
    (boundary.vertex (collar.capEdge edge).finish - boundary.vertex (collar.capEdge edge).start) parameter)

/-- Both original cap-edge endpoints embed as the same actual opposite annular face-edge occurrence. -/
private theorem capEdge_opposite (collar : Collar boundary) (index : Fin 4) :
    collar.geometry.faceEdge (capAnnulusFace index) 1 =
      (VertexSewing.OrientedEdge.map Box.Square.Collar.innerIndex (collar.capEdge index)).reverse := by
  by_cases zero : index.val = 0
  · have same : index = 0 := Fin.ext zero
    subst index
    rfl
  by_cases one : index.val = 1
  · have same : index = 1 := Fin.ext one
    subst index
    rfl
  by_cases two : index.val = 2
  · have same : index = 2 := Fin.ext two
    subst index
    rfl
  have same : index = 3 := Fin.ext (by have bounded := index.isLt; omega0)
  subst index
  rfl

/-- The original cap and its opposite annular side have equal complete geometric inputs at every reversed parameter. -/
theorem cap_edge_inputs (collar : Collar boundary) (edge : Fin 4) (parameter : Fraction.Rational) :
    collar.capEdgeInput edge parameter = collar.edgeInput (capAnnulusFace edge) 1 (1 - parameter) := by
  apply congrArg GeometricApproximation.exact
  have opposite := congrArg (fun actual => collar.geometry.edgePoint actual (1 - parameter))
    (capEdge_opposite collar edge)
  have same := opposite.trans (collar.geometry.edgePoint_reverse
    (VertexSewing.OrientedEdge.map Box.Square.Collar.innerIndex (collar.capEdge edge)) parameter)
  have start := collar.vertex_inner (collar.capEdge edge).start
  have finish := collar.vertex_inner (collar.capEdge edge).finish
  unfold Box.Square.Collar.edgePoint at same
  change _ = Affine.line (collar.vertex (Box.Square.Collar.innerIndex (collar.capEdge edge).start))
    (collar.vertex (Box.Square.Collar.innerIndex (collar.capEdge edge).finish) -
      collar.vertex (Box.Square.Collar.innerIndex (collar.capEdge edge).start)) parameter at same
  rw [start, finish] at same
  exact same.symm

/-- Every original cap-boundary input remains in the retained strip containing its opposite annular occurrence. -/
theorem capEdge_inside (collar : Collar boundary) (edge : Fin 4)
    {parameter : Fraction.Rational} (inside : 0 ≤ parameter ∧ parameter ≤ 1) (position : Nat) :
    (collar.box (Box.Square.Collar.faceStrip (capAnnulusFace edge))).Contains
      ((collar.capEdgeInput edge parameter).sample position) :=
  Eq.mpr (congrArg (fun input =>
    (collar.box (Box.Square.Collar.faceStrip (capAnnulusFace edge))).Contains (input.sample position))
      (collar.cap_edge_inputs edge parameter))
    (collar.geometry.faceEdge_point_inside (capAnnulusFace edge) 1 (reversed_inside inside))

/-- Original cap and annular affine seam programs with both retained preparations and whole-channel comparisons. -/
@[expose] def CapSeamPreparation (collar : Collar boundary) (edge : Fin 4)
    (parameter : Fraction.Rational) (inside : 0 ≤ parameter ∧ parameter ≤ 1) : Type 1 :=
  (cap : Prepared collar (Box.Square.Collar.faceStrip (capAnnulusFace edge)) (collar.capEdgeInput edge parameter)
    (collar.capEdge_inside edge inside)) ×
  (annulus : EdgePreparation collar (capAnnulusFace edge) 1 (1 - parameter) (reversed_inside inside)) ×
    (NamedEquivalent cap.base.name annulus.base.name × NamedEquivalent cap.value.name annulus.value.name)

/-- Attach every original cap-boundary occurrence to its opposite annular side using one shared actual unit cache.

The annular occurrence prepares the original input once. The complete
input equality transports that retained cache and division certificate
to the original cap's positive parameterization. Both actual affine
channels retain their original bank and compare over the entire side.
-/
def prepareCapSeam (collar : Collar boundary) (edge : Fin 4) (parameter : Fraction.Rational)
    (inside : 0 ≤ parameter ∧ parameter ≤ 1) : CapSeamPreparation collar edge parameter inside := by
  let annulus := collar.prepareEdge (capAnnulusFace edge) 1 (1 - parameter) (reversed_inside inside)
  let cap := annulus.castInput (Box.Square.Collar.faceStrip (capAnnulusFace edge))
    (collar.capEdgeInput edge parameter) (collar.cap_edge_inputs edge parameter).symm
    (collar.capEdge_inside edge inside)
  have parameters : Equivalent (collar.capEdgeInput edge parameter).toApproximation
      (collar.edgeInput (capAnnulusFace edge) 1 (1 - parameter)).toApproximation :=
    Equivalent.of_constant_samples _ _ ((collar.capEdgeInput edge parameter).sample 0)
      (fun _ => rfl) (fun _ => (congrArg (fun input => input.sample 0)
        (collar.cap_edge_inputs edge parameter)).symm)
  exact ⟨cap, annulus, cap.respects annulus parameters⟩

end Purelib.Curves.Superelliptic.Charts.Infinity.Boundary.Collar
