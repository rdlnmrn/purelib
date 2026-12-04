module

public import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Seam.Transport
public import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Defect
public import Purelib.Geometry.Rational.Polygon.Turning.Realization

/-! # Independent coordinate scans of original occurrence paths

Each scan uses the original face bank, positive parameter maps and ordered
path targets. Its independently computed segments are distinct from the seam
transport product along the same occurrence path.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Occurrence

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing OccurrenceIncidence Corner Incidence LinkOrder)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {incidence : OccurrenceIncidence gluing}
  {inputs : VectorData FaceData faceCount} {parameter : Rational}

/-- Every original transported corner has zero complete winding. -/
theorem corner_winding (bank : FaceBank owner inputs) (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor) (occurrence : Corner owner) :
    (corner bank positive maps factorPositive occurrence).winding = 0 := rfl

/-- Every original transported corner has strictly positive imaginary direction. -/
theorem corner_im_pos (bank : FaceBank owner inputs) (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor) (occurrence : Corner owner) :
    0 < (corner bank positive maps factorPositive occurrence).direction.value.im := by
  apply Direction.transport_im_pos (maps.get occurrence.face) (factorPositive occurrence.face)
  change 0 < ((bank.get occurrence.face).directions occurrence.position).value.im
  rewrite [(bank.get occurrence.face).direction_eq occurrence.position]
  exact (bank.get occurrence.face).triangle.directionAt_im_pos occurrence.position

namespace SeamPath

/-- Scan the actual ordered target corners of the supplied original occurrence path.

Each coordinate segment and its independent winding comparison is retained by
the realization, using the matching's original face cache and parameter maps.
-/
@[expose] def cornerPath (matching : Matching incidence inputs) (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor) {first last : Corner owner}
    (path : Incidence.Path incidence first last) (base : Direction parameter) :
    Polygon.Turning.Realization positive (corner matching.bank positive maps factorPositive) base path.targets :=
  Polygon.Turning.Realization.ofTurns positive (corner matching.bank positive maps factorPositive) base path.targets
    (fun occurrence _ => ⟨corner_winding matching.bank positive maps factorPositive occurrence,
      corner_im_pos matching.bank positive maps factorPositive occurrence⟩)

/-- The independently scanned chain reads the complete signed sum of its original target corners. -/
theorem cornerPath_turn (matching : Matching incidence inputs) (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor) {first last : Corner owner}
    (path : Incidence.Path incidence first last) (base : Direction parameter) :
    (cornerPath matching positive maps factorPositive path base).chain.turn =
      Lifted.sum positive (corner matching.bank positive maps factorPositive) path.targets :=
  (cornerPath matching positive maps factorPositive path base).chain_turn

/-- The scan's signed crossing count reads the winding of that same original sum. -/
theorem cornerPath_crossings (matching : Matching incidence inputs) (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor) {first last : Corner owner}
    (path : Incidence.Path incidence first last) :
    (cornerPath matching positive maps factorPositive path Direction.one).chain.crossings =
      (Lifted.sum positive (corner matching.bank positive maps factorPositive) path.targets).winding :=
  (cornerPath matching positive maps factorPositive path Direction.one).crossings_eq

/-- At any initial ray, the scan retains the actual positive-cut carry. -/
theorem cornerPath_crossings_carry (matching : Matching incidence inputs) (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor) {first last : Corner owner}
    (path : Incidence.Path incidence first last) (base : Direction parameter) :
    (cornerPath matching positive maps factorPositive path base).chain.crossings =
      (Lifted.sum positive (corner matching.bank positive maps factorPositive) path.targets).winding +
        Direction.carry positive base
          (Lifted.sum positive (corner matching.bank positive maps factorPositive) path.targets).direction := by
  have reading := (cornerPath matching positive maps factorPositive path base).crossings_eq_carry
  rewrite [cornerPath_turn] at reading
  exact reading

/-- The scan's terminal ray reads the initial ray and the same complete original corner sum. -/
theorem cornerPath_terminal (matching : Matching incidence inputs) (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor) {first last : Corner owner}
    (path : Incidence.Path incidence first last) (base : Direction parameter) :
    (cornerPath matching positive maps factorPositive path base).terminal =
      Direction.multiply positive base (Lifted.sum positive (corner matching.bank positive maps factorPositive)
        path.targets).direction :=
  (cornerPath matching positive maps factorPositive path base).terminal_eq

/-- The closed original link's target rotation retains its complete ordered corner sum. -/
theorem closedPath_sum (matching : Matching incidence inputs) (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor) {vertex : Fin vertexCount}
    {order : LinkOrder owner} (link : incidence.VertexLink vertex order) (closed : order.closed = true) :
    Lifted.sum positive (corner matching.bank positive maps factorPositive) (link.closedPath closed).targets =
      Lifted.sum positive (corner matching.bank positive maps factorPositive) order.corners := by
  rewrite [link.closedPath_targets closed, Lifted.sum_append, Lifted.sum_singleton]
  have original := congrArg (Lifted.sum positive (corner matching.bank positive maps factorPositive))
    link.corners_eq_first_cons_tail
  exact (Lifted.compose_comm _ _).trans original.symm

/-- The actual closed link scan reads the complete original ordered corner sum. -/
theorem vertexPath_turn (matching : Matching incidence inputs) (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor) {vertex : Fin vertexCount}
    {order : LinkOrder owner} (link : incidence.VertexLink vertex order) (closed : order.closed = true)
    (base : Direction parameter) :
    (cornerPath matching positive maps factorPositive (link.closedPath closed) base).chain.turn =
      Lifted.sum positive (corner matching.bank positive maps factorPositive) order.corners :=
  (cornerPath_turn matching positive maps factorPositive _ base).trans
    (closedPath_sum matching positive maps factorPositive link closed)

/-- The closed link scan's crossings read the winding of its original ordered corners. -/
theorem vertexPath_crossings (matching : Matching incidence inputs) (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor) {vertex : Fin vertexCount}
    {order : LinkOrder owner} (link : incidence.VertexLink vertex order) (closed : order.closed = true) :
    (cornerPath matching positive maps factorPositive (link.closedPath closed) Direction.one).chain.crossings =
      (Lifted.sum positive (corner matching.bank positive maps factorPositive) order.corners).winding :=
  (cornerPath_crossings matching positive maps factorPositive _).trans
    (congrArg Lifted.winding (closedPath_sum matching positive maps factorPositive link closed))

end SeamPath
end Purelib.Geometry.Surfaces.Triangulation.Occurrence
end
