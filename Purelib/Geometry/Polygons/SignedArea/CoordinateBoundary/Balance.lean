module

public import Purelib.Geometry.Polygons.SignedArea.CoordinateBoundary
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

/-! # Cancellation of exact directed coordinate edge occurrences -/

namespace Purelib.Geometry.Polygons.SignedArea.CoordinateBoundary

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- An exact rational directed edge with both ordered endpoints. -/
public abbrev Edge := Canonical × Canonical

/-- The three original cyclic edges of each triangle, in the same original occurrence order. -/
public def directed : List CoordinateTriangle → List Edge
  | [] => []
  | triangle :: rest =>
      (triangle.first, triangle.second) :: (triangle.second, triangle.third) ::
        (triangle.third, triangle.first) :: directed rest

/-- Sum the signed determinant readings of the actual directed coordinate endpoints. -/
private def readEdges : List Edge → Rational
  | [] => 0
  | edge :: rest => edgeArea edge.1 edge.2 + readEdges rest

/-- Each actual triangle contributes the signed sum of its original three directed edges. -/
private theorem readEdges_directed (faces : List CoordinateTriangle) :
    readEdges (directed faces) = CoordinateFan.areaSum faces := by
  induction faces with
  | nil => rfl
  | cons triangle rest ih =>
    change
      edgeArea triangle.first triangle.second +
        (edgeArea triangle.second triangle.third + (edgeArea triangle.third triangle.first +
          readEdges (directed rest))) = _
    rw [ih]
    change _ = _ + CoordinateFan.areaSum rest
    rw [triangle_area]
    ring1

/-- The original directed-edge fold is additive over the two displayed lists. -/
private theorem readEdges_append (first last : List Edge) :
    readEdges (first ++ last) = readEdges first + readEdges last := by
  induction first with
  | nil => change readEdges last = 0 + readEdges last; ring1
  | cons head tail ih =>
    change edgeArea head.1 head.2 + readEdges (tail ++ last) =
      (edgeArea head.1 head.2 + readEdges tail) + readEdges last
    rw [ih]
    ring1

/-- Reverse the ordered original endpoints. -/
private def reverse (edge : Edge) : Edge := (edge.2, edge.1)

/-- Reversing an exact original directed edge negates its determinant reading. -/
private theorem reverse_read (edge : Edge) : edgeArea (reverse edge).1 (reverse edge).2 = -edgeArea edge.1 edge.2 := by
  dsimp only [reverse, edgeArea]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Reversing all directed occurrences negates their complete signed sum. -/
private theorem readEdges_reversed (edges : List Edge) :
    readEdges (edges.map reverse) = -readEdges edges := by
  induction edges with
  | nil => change (0 : Rational) = -0; ring1
  | cons head tail ih =>
    change edgeArea (reverse head).1 (reverse head).2 + readEdges (tail.map reverse) =
      -(edgeArea head.1 head.2 + readEdges tail)
    rw [reverse_read, ih]
    ring1

/-- Cancel one literal reversed occurrence if present and otherwise retain the submitted edge. -/
private def cancelOne (edge : Edge) : List Edge → List Edge
  | [] => [edge]
  | first :: rest =>
      if first = reverse edge then rest else first :: cancelOne edge rest

/-- Removing one reversed pair preserves the signed change of the original addition. -/
private theorem cancelOne_read (edge : Edge) (before : List Edge) :
    readEdges (cancelOne edge before) = readEdges before + edgeArea edge.1 edge.2 := by
  induction before with
  | nil => change edgeArea edge.1 edge.2 + 0 = 0 + edgeArea edge.1 edge.2; ring1
  | cons first rest ih =>
    by_cases opposite : first = reverse edge
    · rw [show cancelOne edge (first :: rest) = rest by unfold cancelOne; exact ite_eq_left opposite]
      change _ = edgeArea first.1 first.2 + readEdges rest + edgeArea edge.1 edge.2
      rw [opposite, reverse_read]
      ring1
    · rw [show cancelOne edge (first :: rest) = first :: cancelOne edge rest by
        change (if first = reverse edge then rest else first :: cancelOne edge rest) = _
        exact ite_eq_right opposite]
      change edgeArea first.1 first.2 + readEdges (cancelOne edge rest) = _
      rw [ih]
      change _ = (edgeArea first.1 first.2 + readEdges rest) + edgeArea edge.1 edge.2
      ring1

/-- Add one directed occurrence, retaining stationary edges only in the submitted source. -/
private def insert (pending : List Edge) (edge : Edge) : List Edge :=
  if edge.1 = edge.2 then pending else cancelOne edge pending

/-- Insertion changes the signed reading by the exact supplied directed edge. -/
private theorem insert_read (pending : List Edge) (edge : Edge) :
    readEdges (insert pending edge) = readEdges pending + edgeArea edge.1 edge.2 := by
  by_cases stationary : edge.1 = edge.2
  · rw [show insert pending edge = pending by unfold insert; exact ite_eq_left stationary, stationary]
    unfold edgeArea
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · rw [show insert pending edge = cancelOne edge pending by unfold insert; exact ite_eq_right stationary]
    exact cancelOne_read edge pending

/-- Exact reverse-pair cancellation preserves the sum on the same finite occurrence list. -/
private theorem fold_insert_read (initial pending : List Edge) :
    readEdges (pending.foldl insert initial) = readEdges initial + readEdges pending := by
  induction pending generalizing initial with
  | nil => change readEdges initial = readEdges initial + 0; ring1
  | cons first rest ih =>
    change readEdges (rest.foldl insert (insert initial first)) =
      readEdges initial + (edgeArea first.1 first.2 + readEdges rest)
    rw [ih, insert_read]
    ring1

/-- Cancel reversed directed segments and discard stationary edges in the supplied finite order. -/
public def cancelEdges (edges : List Edge) : List Edge :=
  edges.foldl insert []

/-- Compute the unmatched directed edges of the first fan against the oppositely directed second fan.

Only structurally equal reversed endpoints cancel. Stationary edges
have zero determinant and do not create residual work.
-/
public def residual (first last : List CoordinateTriangle) : List Edge :=
  cancelEdges (directed first ++ (directed last).map reverse)

/-- An empty exact geometric residual proves equality of the two signed area sums. -/
public theorem areaSum_eq_of_residual_empty (first last : List CoordinateTriangle)
    (matched : residual first last = []) :
    CoordinateFan.areaSum first = CoordinateFan.areaSum last := by
  have conserved := fold_insert_read [] (directed first ++ (directed last).map reverse)
  change readEdges (residual first last) = 0 + readEdges (directed first ++ (directed last).map reverse) at conserved
  rw [matched, readEdges_append, readEdges_reversed, readEdges_directed, readEdges_directed] at conserved
  change 0 = 0 + (CoordinateFan.areaSum first + -(CoordinateFan.areaSum last)) at conserved
  calc
    _ = (0 + (CoordinateFan.areaSum first + -(CoordinateFan.areaSum last))) + CoordinateFan.areaSum last :=
      by ring1
    _ = _ := by rw [← conserved]; ring1

/-- The determinant of the two differences based at the initial endpoint. -/
private def endpointDeterminant (edge : Edge) (point : Canonical) : Rational :=
  (point.re - edge.1.re) * (edge.2.im - edge.1.im) -
    (point.im - edge.1.im) * (edge.2.re - edge.1.re)

/-- Split at an original endpoint lying strictly inside the segment on either coordinate. -/
private def splitAt (point : Canonical) (edge : Edge) : List Edge :=
  if endpointDeterminant edge point = 0 ∧
      ((edge.1.re < point.re ∧ point.re < edge.2.re) ∨
       (edge.2.re < point.re ∧ point.re < edge.1.re) ∨
       (edge.1.im < point.im ∧ point.im < edge.2.im) ∨
       (edge.2.im < point.im ∧ point.im < edge.1.im)) then
    [(edge.1, point), (point, edge.2)]
  else [edge]

/-- A collinear split preserves the exact signed edge contribution. -/
private theorem splitAt_read (point : Canonical) (edge : Edge) :
    readEdges (splitAt point edge) = edgeArea edge.1 edge.2 := by
  unfold splitAt
  split
  next inside =>
    change edgeArea edge.1 point + (edgeArea point edge.2 + 0) = _
    have balance : edgeArea edge.1 point + (edgeArea point edge.2 + 0) =
        edgeArea edge.1 edge.2 + endpointDeterminant edge point / 2 := by
      unfold edgeArea endpointDeterminant
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    rw [balance, inside.1, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  next =>
    change edgeArea edge.1 edge.2 + 0 = _
    ring1

/-- Cutting a directed list at one supplied point preserves its complete signed reading. -/
private theorem splitEdges_read (point : Canonical) (edges : List Edge) :
    readEdges (edges.flatMap (splitAt point)) = readEdges edges := by
  induction edges with
  | nil => rfl
  | cons edge rest ih =>
    change readEdges (splitAt point edge ++ rest.flatMap (splitAt point)) = edgeArea edge.1 edge.2 + readEdges rest
    rw [readEdges_append, splitAt_read, ih]

/-- Sequential splits at a finite supplied point list preserve the signed reading. -/
private theorem splitPoints_read (points : List Canonical) (edges : List Edge) :
    readEdges (points.foldl (fun remaining point => remaining.flatMap (splitAt point)) edges) =
      readEdges edges := by
  induction points generalizing edges with
  | nil => rfl
  | cons point rest ih =>
    change readEdges (rest.foldl (fun remaining atPoint => remaining.flatMap (splitAt atPoint))
      (edges.flatMap (splitAt point))) = _
    rw [ih, splitEdges_read]

/-- Subdivide the directed segments at their supplied endpoints wherever those endpoints lie strictly inside.

All subdivision points come from the input. The test uses only exact
rational collinearity and interval comparisons, and leaves input
multiplicities and directions in the output list.
-/
public def splitAtEndpoints (edges : List Edge) : List Edge :=
  (edges.map Prod.fst ++ edges.map Prod.snd).foldl (fun remaining point => remaining.flatMap (splitAt point)) edges

set_option genInjectivity false in
/-- The two original fans' already canceled boundary, its further exact subdivision, and remaining unpaired edges. -/
public structure Subdivision (first last : List CoordinateTriangle) where
  /-- The original unmatched directed edges before the endpoint subdivision. -/
  original : List Edge
  /-- The original residue comes from exactly the two supplied signed fans. -/
  original_eq : original = residual first last
  /-- The further directed segments retaining the original directions and multiplicities. -/
  segments : List Edge
  /-- Only the actual unmatched endpoint list determines further splits. -/
  segments_eq : segments = splitAtEndpoints original
  /-- The directed segments that still lack an exact opposite occurrence. -/
  remaining : List Edge
  /-- The remainder comes from cancellation on those same subdivided edges. -/
  remaining_eq : remaining = cancelEdges segments

/-- Subdivide and compare the same two actual boundary occurrence lists. -/
public def subdivide (first last : List CoordinateTriangle) : Subdivision first last :=
  let original := residual first last
  let segments := splitAtEndpoints original
  ⟨original, rfl, segments, rfl, cancelEdges segments, rfl⟩

/-- An empty boundary after exact endpoint subdivision certifies the two original signed fan areas.

Each inserted port is collinear, so its two directed contributions add
to that of its original segment. Reverse-pair cancellation observes
the same signed sum before and after subdivision.
-/
public theorem Subdivision.area_eq {first last : List CoordinateTriangle}
    (saved : Subdivision first last) (matched : saved.remaining = []) :
    CoordinateFan.areaSum first = CoordinateFan.areaSum last := by
  have remaining := fold_insert_read [] saved.segments
  change readEdges (cancelEdges saved.segments) = 0 + readEdges saved.segments at remaining
  rw [← saved.remaining_eq, matched, saved.segments_eq] at remaining
  have conserved : readEdges (splitAtEndpoints saved.original) = readEdges saved.original :=
    splitPoints_read _ _
  rw [conserved, saved.original_eq] at remaining
  have original := fold_insert_read [] (directed first ++ (directed last).map reverse)
  change readEdges (residual first last) = 0 + readEdges (directed first ++ (directed last).map reverse) at original
  rw [original, readEdges_append, readEdges_reversed, readEdges_directed, readEdges_directed] at remaining
  change 0 = 0 + (0 + (CoordinateFan.areaSum first + -CoordinateFan.areaSum last)) at remaining
  calc
    _ = (0 + (0 + (CoordinateFan.areaSum first + -CoordinateFan.areaSum last))) + CoordinateFan.areaSum last :=
      by ring1
    _ = _ := by rw [← remaining]; ring1

end Purelib.Geometry.Polygons.SignedArea.CoordinateBoundary
