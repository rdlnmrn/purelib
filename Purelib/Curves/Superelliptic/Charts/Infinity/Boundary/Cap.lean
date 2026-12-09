module

public import Purelib.Curves.Superelliptic.Charts.Infinity.Boundary
public import Purelib.Geometry.Rational.Box.Square.Cap
import Purelib.Geometry.Rational.Box.Square.Corners
import Purelib.Topology.Surface.Sewing.SewingTree
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Map

/-!
# Oriented parameter caps of original infinity charts

The original positive parameter square has four exact Gaussian corners.
Its two oriented triangles sew along their same reversed diagonal, leaving
the four original exterior sides. Every retained vertex belongs to the
same original unit inverse bank, whose chart has regular parameter projection.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.Boundary

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Mesh.IndexedQuadrilaterals
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates (Progressive)

variable {sheets : Nat} {curve : Curve sheets} {sheet : Fin sheets}

/-- The four exact corners of the original parameter square in positive cyclic order. -/
@[expose] def vertex (boundary : Boundary curve sheet) (index : Fin 4) : Gaussian.Basic.Canonical :=
  Box.Square.corner boundary.radius index

/-- Every original corner remains inside the same retained parameter square. -/
theorem vertex_inside (boundary : Boundary curve sheet) (index : Fin 4) :
    boundary.box.Contains (boundary.vertex index) :=
  Box.Square.corner_inside boundary.radius boundary.radius_positive.le index

/-- Every retained corner is an actual point of the same original parameter boundary. -/
theorem vertex_onBoundary (boundary : Boundary curve sheet) (index : Fin 4) :
    Box.Boundary.OnBoxBoundary boundary.box (boundary.vertex index) :=
  Box.Square.corner_onBoundary boundary.radius boundary.radius_positive.le index

/-- The indexed quadrilateral retains those same four bounded vertices in their positive order. -/
@[expose] def quadrilateral (_boundary : Boundary curve sheet) : IndexedQuadrilateral 4 := Box.Square.quadrilateral

/-- The two oriented parameter triangles of the same original quadrilateral. -/
@[expose] def face (boundary : Boundary curve sheet) (index : Fin 2) : Stokes.OrientedTriangle 4 :=
  boundary.quadrilateral.face index

/-- The exact Gaussian parameter triangle determinant for the retained ordered face. -/
@[expose] def faceArea (boundary : Boundary curve sheet) (index : Fin 2) : Fraction.Rational :=
  Box.Square.faceArea boundary.radius index

/-- Each actual retained parameter triangle has the same positive squared-radius orientation factor. -/
theorem faceArea_eq (boundary : Boundary curve sheet) (index : Fin 2) :
    boundary.faceArea index = 4 * boundary.radius ^ 2 :=
  Box.Square.faceArea_eq boundary.radius index

/-- Both actual parameter faces have strictly positive signed orientation. -/
theorem faceArea_positive (boundary : Boundary curve sheet) (index : Fin 2) : 0 < boundary.faceArea index :=
  (boundary.faceArea_eq index).symm ▸ Fraction.Order.Arithmetic.mul_pos_direct (by decide)
    (Fraction.Order.Arithmetic.pow_pos_direct boundary.radius_positive 2)

/-- Sew the original two parameter triangles along their retained opposite diagonal occurrences.

The same shared sewing constructor retains both original faces, the exact
selected seam positions, its opposite orientation and the resulting cut
patch. The exterior sides remain in their original cyclic order.
-/
@[expose] def cap (boundary : Boundary curve sheet) : SewingTree.SewnPatch boundary.face :=
  Box.Square.cap

/-- The actual sewn parameter cap retains exactly the original four exterior sides. -/
theorem cap_boundary (boundary : Boundary curve sheet) : boundary.cap.boundary = boundary.quadrilateral.boundary := rfl

/-- The same original diagonal is the sole retained seam of the parameter cap. -/
theorem cap_seams (boundary : Boundary curve sheet) : boundary.cap.seams = [boundary.quadrilateral.diagonal] := rfl

/-- The sewn parameter cap retains both original oriented face occurrences in their original order. -/
theorem cap_faces (boundary : Boundary curve sheet) : boundary.cap.faceIndices = [(0 : Fin 2), (1 : Fin 2)] := rfl

/-- Original unit inverse caches at one retained geometric parameter vertex of the cap. -/
@[expose] def vertexCoordinate (boundary : Boundary curve sheet) (index : Fin 4) :
    boundary.bank.Coordinate (boundary.vertex index) (boundary.refines_bank.contains (boundary.vertex_inside index)) :=
  boundary.bank.coordinate (boundary.vertex index) (boundary.refines_bank.contains (boundary.vertex_inside index))

/-- The original unit coordinate map at each retained geometric vertex of the cap. -/
@[expose] def vertexImage (boundary : Boundary curve sheet) (index : Fin 4) :=
  boundary.bank.image (boundary.vertex index) (boundary.refines_bank.contains (boundary.vertex_inside index))
    (boundary.vertexCoordinate index)

/-- Every retained vertex image satisfies the same actual balanced infinity power equation. -/
def vertex_equation (boundary : Boundary curve sheet) (index : Fin 4) :
    Approximation.Gaussian.Equivalence.NamedEquivalent
      (Approximation.Gaussian.Name.Coherent.Power.positivePower (boundary.vertexImage index).2 (sheets - 1)).name
      (Polynomial.Approximation.Gaussian.Evaluation.Horner.polynomialEval
        (curve.infinityPolynomial curve.infinityBasePower) (boundary.vertexImage index).1).name :=
  boundary.bank.image_equation (boundary.vertex index)
    (boundary.refines_bank.contains (boundary.vertex_inside index)) (boundary.vertexCoordinate index)

/-- The original unit chart's paired coordinate map is regular on both actual cap faces and at infinity's center.

The original parameter projection has exact slope one. Its retained
unit-inverse jet contributes a nonnegative quadrance through the same bank,
so the combined chart derivative is bounded below by one at every stage.
-/
theorem chart_regular (boundary : Boundary curve sheet) (first second : Gaussian.Basic.Canonical)
    (firstInside : boundary.box.Contains first) (secondInside : boundary.box.Contains second) (stage : Nat) :
    let jet := RootIsolation.Power.Track.Neighborhood.Coordinates.Jet.ofCoordinates boundary.bank
      first second (boundary.refines_bank.contains firstInside) (boundary.refines_bank.contains secondInside)
      (boundary.bank.coordinate first (boundary.refines_bank.contains firstInside))
      (boundary.bank.coordinate second (boundary.refines_bank.contains secondInside))
    1 ≤ Gaussian.Basic.Canonical.normSq (jet.parameterTrace.certificate stage).slope +
      Gaussian.Basic.Canonical.normSq (jet.uniformTrace.certificate stage).slope :=
  RootIsolation.Power.Track.Neighborhood.Coordinates.Jet.image_regular _ stage

end Purelib.Curves.Superelliptic.Charts.Infinity.Boundary
