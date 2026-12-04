module

public import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Seam.Winding
public import Purelib.Geometry.Rational.Polygon.Turning.Reversal
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Coordinate caches for original closed occurrence stars

The same closed occurrence path supplies its seam transport and independently
scanned corners. A doubled original face traversal and the reversed corner scan
retain their coordinate points and full signed turns.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Occurrence

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing OccurrenceIncidence LinkOrder)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Polynomial.Winding.Polygon

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {incidence : OccurrenceIncidence gluing}
  {inputs : VectorData FaceData faceCount} {parameter : Rational}

namespace SeamPath

/-- Scan two copies of the three actual corners of an original face. -/
@[expose] def facePeriod (matching : Matching incidence inputs) (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor) (face : Fin faceCount)
    (base : Direction parameter) :
    Polygon.Turning.Realization positive (corner matching.bank positive maps factorPositive) base
      [⟨face, 0⟩, ⟨face, 1⟩, ⟨face, 2⟩, ⟨face, 0⟩, ⟨face, 1⟩, ⟨face, 2⟩] :=
  Polygon.Turning.Realization.ofTurns positive (corner matching.bank positive maps factorPositive) base _
    (fun occurrence _ => ⟨corner_winding matching.bank positive maps factorPositive occurrence,
      corner_im_pos matching.bank positive maps factorPositive occurrence⟩)

/-- The actual three original face corners make a half turn after parameter transport. -/
theorem face_halfTurn (matching : Matching incidence inputs) (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor) (face : Fin faceCount) :
    Lifted.compose (Lifted.compose (corner matching.bank positive maps factorPositive ⟨face, 0⟩)
      (corner matching.bank positive maps factorPositive ⟨face, 1⟩))
      (corner matching.bank positive maps factorPositive ⟨face, 2⟩) = Lifted.halfTurn positive := by
  have original := (matching.bank.get face).cornerTurns_halfTurn
  have transported := congrArg (Lifted.transport (maps.get face) (factorPositive face) positive) original
  rewrite [Lifted.transport_compose, Lifted.transport_compose, Lifted.transport_halfTurn] at transported
  exact transported

/-- The independent face period has one full lifted turn. -/
theorem facePeriod_turn (matching : Matching incidence inputs) (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor) (face : Fin faceCount)
    (base : Direction parameter) :
    (facePeriod matching positive maps factorPositive face base).chain.turn = Lifted.fullTurn positive := by
  have half : Lifted.sum positive (corner matching.bank positive maps factorPositive)
      [⟨face, 0⟩, ⟨face, 1⟩, ⟨face, 2⟩] = Lifted.halfTurn positive := by
    change Lifted.compose (corner matching.bank positive maps factorPositive ⟨face, 0⟩)
      (Lifted.compose (corner matching.bank positive maps factorPositive ⟨face, 1⟩)
        (Lifted.compose (corner matching.bank positive maps factorPositive ⟨face, 2⟩) (Lifted.zero positive))) = _
    rewrite [Lifted.compose_zero, ← Lifted.compose_assoc]
    exact face_halfTurn matching positive maps factorPositive face
  have doubled := Lifted.sum_append positive (corner matching.bank positive maps factorPositive)
    [⟨face, 0⟩, ⟨face, 1⟩, ⟨face, 2⟩] [⟨face, 0⟩, ⟨face, 1⟩, ⟨face, 2⟩]
  exact (facePeriod matching positive maps factorPositive face base).chain_turn.trans
    (doubled.trans ((congrArg₂ Lifted.compose half half).trans (Lifted.halfTurn_compose positive)))

set_option genInjectivity false in
/-- Retained coordinate and transport caches for one original closed occurrence link.

The period begins at the terminal ray of the original corner scan. The reverse
retains that exact scan, and the seam transport belongs to the same closed path.
-/
structure Star (matching : Matching incidence inputs) (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor)
    {vertex : Fin vertexCount} {order : LinkOrder owner}
    (link : incidence.VertexLink vertex order) (closed : order.closed = true)
    (bank : SeamBank matching (fun face => maps.get face) factorPositive) (base : Direction parameter) where
  /-- The actual transport on the same closed occurrence path. -/
  transport : Transport bank (link.closedPath closed)
  /-- The independent original corner scan. -/
  corners : Polygon.Turning.Realization positive (corner matching.bank positive maps factorPositive)
    base (link.closedPath closed).targets
  /-- The exact reversed scan of those corner points. -/
  backward : Polygon.Turning.Chain.Reversal
    Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate.coordinatePolynomial parameter positive
    (Polygon.Turning.point base) corners.points
  /-- The reversed scan retains the original chain. -/
  backward_original : backward.original = corners.chain
  /-- The original face period, starting at the corner scan's terminal ray. -/
  period : Polygon.Turning.Realization positive (corner matching.bank positive maps factorPositive) corners.terminal
    [⟨link.first.face, 0⟩, ⟨link.first.face, 1⟩, ⟨link.first.face, 2⟩,
      ⟨link.first.face, 0⟩, ⟨link.first.face, 1⟩, ⟨link.first.face, 2⟩]

constructive_injectivity Star

/-- Construct the star caches while retaining the supplied original closed-path transport. -/
@[expose] def Star.ofLink (matching : Matching incidence inputs) (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor)
    {vertex : Fin vertexCount} {order : LinkOrder owner}
    (link : incidence.VertexLink vertex order) (closed : order.closed = true)
    (bank : SeamBank matching (fun face => maps.get face) factorPositive)
    (retained : Transport bank (link.closedPath closed)) (base : Direction parameter) :
    Star matching positive maps factorPositive link closed bank base :=
  let path := link.closedPath closed
  let corners := cornerPath matching positive maps factorPositive path base
  ⟨retained, corners, corners.chain.reverse, rfl,
    facePeriod matching positive maps factorPositive link.first.face corners.terminal⟩

/-- The period and reversed corner scans derive the original closed-link contribution. -/
theorem Star.turn {matching : Matching incidence inputs} {positive : 0 < parameter}
    {maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter)}
    {factorPositive : ∀ index, 0 < (maps.get index).factor}
    {vertex : Fin vertexCount} {order : LinkOrder owner}
    {link : incidence.VertexLink vertex order} {closed : order.closed = true}
    {bank : SeamBank matching (fun face => maps.get face) factorPositive} {base : Direction parameter}
    (star : Star matching positive maps factorPositive link closed bank base) :
    Lifted.compose star.period.chain.turn star.backward.turn =
      vertexContribution matching.bank order positive maps factorPositive := by
  have original : star.corners.chain.turn =
      Lifted.sum positive (corner matching.bank positive maps factorPositive) order.corners :=
    star.corners.chain_turn.trans (closedPath_sum matching positive maps factorPositive link closed)
  have reversed := star.backward.turn_eq.trans
    ((congrArg (fun chain => chain.turn.inverse) star.backward_original).trans (congrArg Lifted.inverse original))
  have period := star.period.chain_turn.trans
    ((facePeriod matching positive maps factorPositive link.first.face star.corners.terminal).chain_turn.symm.trans
      (facePeriod_turn matching positive maps factorPositive link.first.face star.corners.terminal))
  unfold vertexContribution
  rewrite [closed]
  exact congrArg₂ Lifted.compose period reversed

section StarReadback

variable {matching : Matching incidence inputs} {positive : 0 < parameter}
  {maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter)}
  {factorPositive : ∀ index, 0 < (maps.get index).factor}
  {vertex : Fin vertexCount} {order : LinkOrder owner}
  {link : incidence.VertexLink vertex order} {closed : order.closed = true}
  {bank : SeamBank matching (fun face => maps.get face) factorPositive} {base : Direction parameter}
  (star : Star matching positive maps factorPositive link closed bank base)

/-- The star retains one positive occurrence of its original vertex. -/
@[expose] def Star.occurrences (_star : Star matching positive maps factorPositive link closed bank base) :
    List (Fin vertexCount × Bool) := [(vertex, false)]

/-- The retained period scanner computes the actual full face turn. -/
theorem Star.period_turn : star.period.chain.turn = Lifted.fullTurn positive :=
  star.period.chain_turn.trans
    ((facePeriod matching positive maps factorPositive link.first.face star.corners.terminal).chain_turn.symm.trans
      (facePeriod_turn matching positive maps factorPositive link.first.face star.corners.terminal))

/-- The face period returns to its original coordinate point. -/
theorem Star.period_closed :
    Polygon.Chain.terminal (Polygon.Turning.point star.corners.terminal) star.period.points =
      Polygon.Turning.point star.corners.terminal := by
  have phase := congrArg Lifted.direction (star.period.chain_turn.symm.trans star.period_turn)
  exact star.period.terminal_point.trans (congrArg Polygon.Turning.point
    (star.period.terminal_eq.trans ((congrArg (Direction.multiply positive star.corners.terminal) phase).trans
      (Direction.multiply_one positive star.corners.terminal))))

/-- The original face period joins the exact reverse of the original corner scan. -/
theorem Star.join :
    Polygon.Chain.terminal (Polygon.Turning.point star.corners.terminal) star.period.points =
      star.backward.source :=
  star.period_closed.trans (star.corners.terminal_point.symm.trans star.backward.source_eq.symm)

/-- The joined period and reverse end at the original scan's initial point. -/
theorem Star.terminal :
    Polygon.Chain.terminal (Polygon.Turning.point star.corners.terminal)
        (star.period.points ++ star.backward.targets) = Polygon.Turning.point base := by
  rewrite [Polygon.Chain.terminal_append, star.join, star.backward.targets_eq]
  exact (congrArg (fun source => Polygon.Chain.terminal source
    (Polygon.Chain.reversedTargets (Polygon.Turning.point base) star.corners.points)) star.backward.source_eq).trans
    (Polygon.Chain.terminal_reversedTargets (Polygon.Turning.point base) star.corners.points)

/-- The original period's independent raw scanner reads four quarter turns. -/
theorem Star.period_raw :
    Basic.chainRaw coordinatePolynomial (Polygon.Turning.point star.corners.terminal) star.period.points = 4 := by
  have raw := star.period.chain.raw_eq_four_mul_of_closed star.period_closed
  rewrite [star.period_turn] at raw
  exact raw

/-- The joined scanner reads the face period minus the original corner scan. -/
theorem Star.raw :
    Basic.chainRaw coordinatePolynomial (Polygon.Turning.point star.corners.terminal)
        (star.period.points ++ star.backward.targets) =
      4 - Basic.chainRaw coordinatePolynomial (Polygon.Turning.point base) star.corners.points := by
  have raw := Basic.chainRaw_append coordinatePolynomial (Polygon.Turning.point star.corners.terminal)
    star.period.points star.backward.targets
  have tail := congrArg (fun source => Basic.chainRaw coordinatePolynomial source star.backward.targets) star.join
  exact raw.trans ((congrArg₂ (fun left right : Int => left + right) star.period_raw
    (tail.trans star.backward.raw_eq)).trans (by ring1))

/-- The joined scanner retains both endpoint phases and the original signed crossing count. -/
theorem Star.raw_crossings :
    Basic.chainRaw coordinatePolynomial (Polygon.Turning.point star.corners.terminal)
        (star.period.points ++ star.backward.targets) =
      Polygon.Turning.vertexQuarterPhase coordinatePolynomial (Polygon.Turning.point base) -
      Polygon.Turning.vertexQuarterPhase coordinatePolynomial (Polygon.Turning.point star.corners.terminal) +
        4 * (1 - star.corners.chain.crossings) := by
  have raw := star.corners.chain.raw_eq
  rewrite [star.corners.terminal_point] at raw
  rewrite [star.raw, raw]
  ring1

end StarReadback

end SeamPath
end Purelib.Geometry.Surfaces.Triangulation.Occurrence
end
