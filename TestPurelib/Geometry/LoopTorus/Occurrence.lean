module

import Purelib.Data.Vector.Basic
import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement.CenterDefect
import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement.Filling
import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement.FillingComparison
import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement.FillingTransport
import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement.FillingTurn
import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement.HalfExchange
import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement.MidpointDefect
import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement.Seam
import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement.Seam.Frames
import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement.WordLift
import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Seam.Filling
import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Seam.Ray
import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Seam.Star
import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Seam.Star.Action
import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Seam.Star.Ray
import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Seam.Transport
import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Seam.Winding
import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Seam.Word
import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Seam.Word.Homotopy
import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression
import Purelib.Geometry.Surfaces.Triangulation.Turning.Global
import Purelib.Tactic.Ring
import TestPurelib.Geometry.LoopTorusMetric
import TestPurelib.Topology.Surface.LoopTorus

/-!
# Loop-torus occurrence seam and refinement regressions

Consolidated regressions for occurrence rays, stars, windings, words,
homotopy, fillings, and barycentric refinement on the loop torus.
-/

namespace TestPurelib.Geometry.LoopTorus.Occurrence

open Purelib.Geometry.Surfaces.Triangulation.Occurrence.SeamPath (Transport Star)

namespace LoopTorusOccurrenceRay

open TestPurelib.Topology.Surface
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Data.Rat.Fraction (Rational)

/-- The original checked closed link retains its original corner endpoints. -/
private def path := LoopTorus.link.closedPath rfl

/-- The bank retains the original matching's transitions and inverses. -/
private def bank := Occurrence.SeamBank.ofMatching LoopTorusMetric.originalMatching
  (fun face => LoopTorusMetric.originalMaps.get face) LoopTorusMetric.originalMaps_positive

/-- The transport uses exactly that bank and original path. -/
private def transport := Transport.ofPath bank path

/-- The source vector is the actual outgoing edge of the original first face. -/
private def vector : Point Rational :=
  (LoopTorusMetric.originalMatching.bank.get LoopTorus.link.first.face).triangle.edgeVectorAt
    LoopTorus.link.first.position

/-- The source edge carries its original nonzero certificate. -/
private theorem vector_nonzero : vector ≠ ⟨0, 0⟩ :=
  (LoopTorusMetric.originalMatching.bank.get LoopTorus.link.first.face).triangle.edgeVectorAt_nonzero
    LoopTorus.link.first.position

/-- The actual closed path transports the original nonzero edge by the original corner sum. -/
private theorem actual_ray :
    Occurrence.ray LoopTorusMetric.originalMatching.bank LoopTorusMetric.originalMaps LoopTorus.link.first
      (transform transport.map.matrix vector) (Purelib.Geometry.Plane.Point.Vector.transform_nonzero
        transport.map vector vector_nonzero) =
      Direction.multiply (by decide) (Lifted.sum (by decide)
        (Occurrence.corner LoopTorusMetric.originalMatching.bank (by decide) LoopTorusMetric.originalMaps
          LoopTorusMetric.originalMaps_positive) path.targets).direction
        (Occurrence.ray LoopTorusMetric.originalMatching.bank LoopTorusMetric.originalMaps
          LoopTorus.link.first vector vector_nonzero) :=
  Transport.ray_path bank path transport vector vector_nonzero

/-- The independently computed scan ends at the same actual transported original vector. -/
private theorem actual_endpoint :
    (Occurrence.SeamPath.cornerPath LoopTorusMetric.originalMatching (by decide) LoopTorusMetric.originalMaps
      LoopTorusMetric.originalMaps_positive path
      (Occurrence.ray LoopTorusMetric.originalMatching.bank LoopTorusMetric.originalMaps
        LoopTorus.link.first vector vector_nonzero)).terminal =
    Occurrence.ray LoopTorusMetric.originalMatching.bank LoopTorusMetric.originalMaps LoopTorus.link.first
      (transform transport.map.matrix vector) (Purelib.Geometry.Plane.Point.Vector.transform_nonzero
        transport.map vector vector_nonzero) :=
  Transport.cornerPath_endpoint bank path transport vector vector_nonzero

/-- The same transport contains all six original signed crossings in order. -/
private theorem actual_product : transport.map = Occurrence.SeamPath.crossingsMatrix bank
    [(⟨0, by decide⟩, false), (⟨1, by decide⟩, true), (⟨2, by decide⟩, false),
     (⟨0, by decide⟩, true), (⟨1, by decide⟩, false), (⟨2, by decide⟩, true)] := by
  have entries := path.crossings_eq_of_source_slots
    ([(⟨0, by decide⟩, false), (⟨1, by decide⟩, true), (⟨2, by decide⟩, false),
      (⟨0, by decide⟩, true), (⟨1, by decide⟩, false), (⟨2, by decide⟩, true)] :
      List (Fin LoopTorus.owner.internalEdges.length × Bool)) (by
        unfold path
        rewrite [LoopTorus.link.closedPath_sources rfl]
        rfl)
  exact transport.map_eq.trans ((Occurrence.SeamPath.matrix_crossings bank path).trans
    (congrArg (Occurrence.SeamPath.crossingsMatrix bank) entries))

end LoopTorusOccurrenceRay

namespace LoopTorusOccurrenceStar

open TestPurelib.Topology.Surface
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Polynomial.Winding.Polygon

/-- The original closed link and its retained seam transport. -/
private def path := LoopTorus.link.closedPath rfl

/-- The original matching's cell-indexed transport bank. -/
private def bank := Occurrence.SeamBank.ofMatching LoopTorusMetric.originalMatching
  (fun face => LoopTorusMetric.originalMaps.get face) LoopTorusMetric.originalMaps_positive

/-- The original path transport is supplied directly to the star. -/
private def transport := Transport.ofPath bank path

/-- The actual closed star retains the original transport and coordinate scans. -/
private def star := Star.ofLink LoopTorusMetric.originalMatching (by decide)
  LoopTorusMetric.originalMaps LoopTorusMetric.originalMaps_positive LoopTorus.link rfl bank transport Direction.one

/-- The independent period and reversed corners derive the original vertex contribution. -/
private theorem star_turn : Lifted.compose star.period.chain.turn star.backward.turn =
    Occurrence.vertexContribution LoopTorusMetric.originalMatching.bank LoopTorus.order (by decide)
      LoopTorusMetric.originalMaps LoopTorusMetric.originalMaps_positive := star.turn

/-- The joined period and reversed corner path return to the original starting point. -/
private theorem star_terminal :
    Polygon.Chain.terminal (Polygon.Turning.point star.corners.terminal)
      (star.period.points ++ star.backward.targets) =
      Polygon.Turning.point (Direction.one : Direction (1 : Rational)) := star.terminal

/-- The independent raw scan retains both endpoint phases and the original crossing count. -/
private theorem star_raw :
    Basic.chainRaw coordinatePolynomial (Polygon.Turning.point star.corners.terminal)
        (star.period.points ++ star.backward.targets) =
      Polygon.Turning.vertexQuarterPhase coordinatePolynomial
        (Polygon.Turning.point (Direction.one : Direction (1 : Rational))) -
      Polygon.Turning.vertexQuarterPhase coordinatePolynomial (Polygon.Turning.point star.corners.terminal) +
        4 * (1 - star.corners.chain.crossings) := star.raw_crossings

/-- The original positive vertex occurrence remains distinct from the corner scan. -/
private theorem star_occurrence : star.occurrences = [(0, false)] := rfl

/-- The supplied transport is retained exactly. -/
private theorem star_transport : star.transport = transport := rfl

/-- The ordered path keeps all six original corner occurrences. -/
private theorem target_order : path.targets =
    [⟨1, 2⟩, ⟨0, 2⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩] := by
  unfold path
  rewrite [LoopTorus.link.closedPath_targets rfl]
  rfl

/-- The original signed cell occurrences remain in their original order. -/
private theorem transport_order : star.transport.map = Occurrence.SeamPath.crossingsMatrix bank
    [(⟨0, by decide⟩, false), (⟨1, by decide⟩, true), (⟨2, by decide⟩, false),
     (⟨0, by decide⟩, true), (⟨1, by decide⟩, false), (⟨2, by decide⟩, true)] := by
  have entries := path.crossings_eq_of_source_slots
    ([(⟨0, by decide⟩, false), (⟨1, by decide⟩, true), (⟨2, by decide⟩, false),
      (⟨0, by decide⟩, true), (⟨1, by decide⟩, false), (⟨2, by decide⟩, true)] :
      List (Fin LoopTorus.owner.internalEdges.length × Bool)) (by
        unfold path
        rewrite [LoopTorus.link.closedPath_sources rfl]
        rfl)
  exact transport.map_eq.trans ((Occurrence.SeamPath.matrix_crossings bank path).trans
    (congrArg (Occurrence.SeamPath.crossingsMatrix bank) entries))

end LoopTorusOccurrenceStar

namespace LoopTorusOccurrenceStarAction

open TestPurelib.Topology.Surface
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (transform transform_nonzero)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Data.Rat.Fraction (Rational)

/-- The original ordered closed occurrence path. -/
private def path := LoopTorus.link.closedPath rfl
/-- The original matching's seam bank. -/
private def bank := Occurrence.SeamBank.ofMatching LoopTorusMetric.originalMatching
  (fun face => LoopTorusMetric.originalMaps.get face) LoopTorusMetric.originalMaps_positive
/-- The actual transport of the original occurrence path. -/
private def transport := Transport.ofPath bank path

/-- The six signed crossings remain in their original order. -/
private theorem transport_order : transport.map = Occurrence.SeamPath.crossingsMatrix bank
    [(⟨0, by decide⟩, false), (⟨1, by decide⟩, true), (⟨2, by decide⟩, false),
     (⟨0, by decide⟩, true), (⟨1, by decide⟩, false), (⟨2, by decide⟩, true)] := by
  have entries := path.crossings_eq_of_source_slots
    ([(⟨0, by decide⟩, false), (⟨1, by decide⟩, true), (⟨2, by decide⟩, false),
      (⟨0, by decide⟩, true), (⟨1, by decide⟩, false), (⟨2, by decide⟩, true)] :
      List (Fin LoopTorus.owner.internalEdges.length × Bool)) (by
        unfold path
        rewrite [LoopTorus.link.closedPath_sources rfl]
        rfl)
  exact transport.map_eq.trans ((Occurrence.SeamPath.matrix_crossings bank path).trans
    (congrArg (Occurrence.SeamPath.crossingsMatrix bank) entries))

/-- The actual inverse transport acts on every supplied nonzero original vector. -/
private theorem inverse_action (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    let star := Star.ofInverse LoopTorusMetric.originalMatching (by decide)
      LoopTorusMetric.originalMaps LoopTorusMetric.originalMaps_positive LoopTorus.link rfl bank transport
      vector nonzero
    Occurrence.ray LoopTorusMetric.originalMatching.bank LoopTorusMetric.originalMaps LoopTorus.link.first
        (transform star.transport.map.inverse.matrix vector)
        (transform_nonzero star.transport.map.inverse vector nonzero) =
      Direction.multiply (by decide) (Lifted.compose star.period.chain.turn star.backward.turn).direction
        (Occurrence.ray LoopTorusMetric.originalMatching.bank LoopTorusMetric.originalMaps
          LoopTorus.link.first vector nonzero) :=
  Star.ofInverse_ray LoopTorusMetric.originalMatching (by decide)
    LoopTorusMetric.originalMaps LoopTorusMetric.originalMaps_positive LoopTorus.link rfl bank transport vector nonzero

end LoopTorusOccurrenceStarAction

namespace LoopTorusOccurrenceStarRay

open TestPurelib.Topology.Surface
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Rational
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Polynomial.Winding.Polygon

/-- The original closed occurrence path. -/
private def path := LoopTorus.link.closedPath rfl
/-- The original matching bank. -/
private def bank := Occurrence.SeamBank.ofMatching LoopTorusMetric.originalMatching
  (fun face => LoopTorusMetric.originalMaps.get face) LoopTorusMetric.originalMaps_positive
/-- Transport along the original path. -/
private def transport := Transport.ofPath bank path
/-- The original outgoing edge vector. -/
private def vector : Point Rational :=
  (LoopTorusMetric.originalMatching.bank.get LoopTorus.link.first.face).triangle.edgeVectorAt
    LoopTorus.link.first.position
/-- The original edge is nonzero. -/
private theorem vector_nonzero : vector ≠ ⟨0, 0⟩ :=
  (LoopTorusMetric.originalMatching.bank.get LoopTorus.link.first.face).triangle.edgeVectorAt_nonzero
    LoopTorus.link.first.position

/-- The original star based at the inverse image of that vector. -/
private def star := Star.ofInverse LoopTorusMetric.originalMatching (by decide)
  LoopTorusMetric.originalMaps LoopTorusMetric.originalMaps_positive LoopTorus.link rfl bank transport
  vector vector_nonzero

/-- The supplied original transport is retained by the independently scanned star. -/
private theorem star_transport : star.transport = transport := rfl

/-- The terminal ray is the actual reading of the original nonzero vector. -/
private theorem star_endpoint : star.corners.terminal =
    Occurrence.ray LoopTorusMetric.originalMatching.bank LoopTorusMetric.originalMaps
      LoopTorus.link.first vector vector_nonzero :=
  Star.ofInverse_endpoint LoopTorusMetric.originalMatching (by decide)
    LoopTorusMetric.originalMaps LoopTorusMetric.originalMaps_positive LoopTorus.link rfl bank transport
    vector vector_nonzero

/-- The same period and reversed scan derive the original vertex contribution. -/
private theorem star_turn : Lifted.compose star.period.chain.turn star.backward.turn =
    Occurrence.vertexContribution LoopTorusMetric.originalMatching.bank LoopTorus.order (by decide)
      LoopTorusMetric.originalMaps LoopTorusMetric.originalMaps_positive := star.turn

/-- The scan preserves the signed raw crossing and both actual endpoint phases. -/
private theorem star_raw :
    Basic.chainRaw coordinatePolynomial (Polygon.Turning.point star.corners.terminal)
        (star.period.points ++ star.backward.targets) =
      Polygon.Turning.vertexQuarterPhase coordinatePolynomial
        (Polygon.Turning.point (Star.inverseBase LoopTorusMetric.originalMatching
          LoopTorusMetric.originalMaps LoopTorus.link rfl bank transport vector vector_nonzero)) -
      Polygon.Turning.vertexQuarterPhase coordinatePolynomial
        (Polygon.Turning.point (Occurrence.ray LoopTorusMetric.originalMatching.bank LoopTorusMetric.originalMaps
          LoopTorus.link.first vector vector_nonzero)) + 4 * (1 - star.corners.chain.crossings) :=
  Star.ofInverse_raw LoopTorusMetric.originalMatching (by decide)
    LoopTorusMetric.originalMaps LoopTorusMetric.originalMaps_positive LoopTorus.link rfl bank transport
    vector vector_nonzero

/-- All six signed cell occurrences remain in the supplied transport's original order. -/
private theorem transport_order : star.transport.map = Occurrence.SeamPath.crossingsMatrix bank
    [(⟨0, by decide⟩, false), (⟨1, by decide⟩, true), (⟨2, by decide⟩, false),
     (⟨0, by decide⟩, true), (⟨1, by decide⟩, false), (⟨2, by decide⟩, true)] := by
  have entries := path.crossings_eq_of_source_slots
    ([(⟨0, by decide⟩, false), (⟨1, by decide⟩, true), (⟨2, by decide⟩, false),
      (⟨0, by decide⟩, true), (⟨1, by decide⟩, false), (⟨2, by decide⟩, true)] :
      List (Fin LoopTorus.owner.internalEdges.length × Bool)) (by
        unfold path
        rewrite [LoopTorus.link.closedPath_sources rfl]
        rfl)
  exact transport.map_eq.trans ((Occurrence.SeamPath.matrix_crossings bank path).trans
    (congrArg (Occurrence.SeamPath.crossingsMatrix bank) entries))

end LoopTorusOccurrenceStarRay

namespace LoopTorusOccurrenceWinding

open TestPurelib.Topology.Surface
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Topology.Surface.Triangulation (Corner)

/-- The original checked link supplies the actual closed occurrence path. -/
private def path := LoopTorus.link.closedPath rfl

/-- The original matching supplies a distinct retained seam bank and path product. -/
private def seamBank := Occurrence.SeamBank.ofMatching LoopTorusMetric.originalMatching
  (fun face => LoopTorusMetric.originalMaps.get face) LoopTorusMetric.originalMaps_positive

/-- This is the original seam transport, kept separately from the coordinate scan. -/
private def transport := Transport.ofPath seamBank path

/-- The independently scanned original corners use the same matching and positive maps. -/
private def scan := Occurrence.SeamPath.cornerPath LoopTorusMetric.originalMatching (by decide)
  LoopTorusMetric.originalMaps LoopTorusMetric.originalMaps_positive path Direction.one

/-- The scan reads the original checked order's complete signed sum. -/
private theorem scan_turn : scan.chain.turn =
    Lifted.sum (by decide) (Occurrence.corner LoopTorusMetric.originalMatching.bank (by decide)
      LoopTorusMetric.originalMaps LoopTorusMetric.originalMaps_positive) LoopTorus.order.corners :=
  Occurrence.SeamPath.vertexPath_turn LoopTorusMetric.originalMatching (by decide)
    LoopTorusMetric.originalMaps LoopTorusMetric.originalMaps_positive LoopTorus.link rfl Direction.one

/-- Its actual crossings read the winding of those same original corners. -/
private theorem scan_crossings : scan.chain.crossings =
    (Lifted.sum (by decide) (Occurrence.corner LoopTorusMetric.originalMatching.bank (by decide)
      LoopTorusMetric.originalMaps LoopTorusMetric.originalMaps_positive) LoopTorus.order.corners).winding :=
  Occurrence.SeamPath.vertexPath_crossings LoopTorusMetric.originalMatching (by decide)
    LoopTorusMetric.originalMaps LoopTorusMetric.originalMaps_positive LoopTorus.link rfl

/-- The original path targets are the actual rotated corner occurrences, including their face indices. -/
private theorem target_order : path.targets =
    [⟨1, 2⟩, ⟨0, 2⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩] := by
  unfold path
  rewrite [LoopTorus.link.closedPath_targets rfl]
  rfl

/-- The independently scanned terminal ray reads its complete original target sum. -/
private theorem scan_terminal : scan.terminal =
    Direction.multiply (by decide) Direction.one
      (Lifted.sum (by decide) (Occurrence.corner LoopTorusMetric.originalMatching.bank (by decide)
        LoopTorusMetric.originalMaps LoopTorusMetric.originalMaps_positive) path.targets).direction :=
  Occurrence.SeamPath.cornerPath_terminal LoopTorusMetric.originalMatching (by decide)
    LoopTorusMetric.originalMaps LoopTorusMetric.originalMaps_positive path Direction.one

/-- The actual product retains the six original signed cell positions in their original order. -/
private theorem transport_order : transport.map = Occurrence.SeamPath.crossingsMatrix seamBank
    [(⟨0, by decide⟩, false), (⟨1, by decide⟩, true), (⟨2, by decide⟩, false),
     (⟨0, by decide⟩, true), (⟨1, by decide⟩, false), (⟨2, by decide⟩, true)] := by
  have entries := path.crossings_eq_of_source_slots
    ([(⟨0, by decide⟩, false), (⟨1, by decide⟩, true), (⟨2, by decide⟩, false),
      (⟨0, by decide⟩, true), (⟨1, by decide⟩, false), (⟨2, by decide⟩, true)] :
      List (Fin LoopTorus.owner.internalEdges.length × Bool)) (by
        unfold path
        rewrite [LoopTorus.link.closedPath_sources rfl]
        rfl)
  exact transport.map_eq.trans ((Occurrence.SeamPath.matrix_crossings seamBank path).trans
    (congrArg (Occurrence.SeamPath.crossingsMatrix seamBank) entries))

/-- Distinct original face corners project to the same sole vertex labels. -/
private theorem repeated_labels :
    (LoopTorus.owner.faces 0).first = (LoopTorus.owner.faces 1).first := by decide

end LoopTorusOccurrenceWinding

namespace LoopTorusOccurrenceWord

open TestPurelib.Topology.Surface
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

/-- The actual original six-crossing closed link viewed at its original face. -/
private def word := Occurrence.Word.ofPath (LoopTorus.link.closedPath rfl)

/-- The original ordered signed cell occurrences survive conversion. -/
private theorem crossings : word.crossings =
    [(⟨0, by decide⟩, false), (⟨1, by decide⟩, true), (⟨2, by decide⟩, false),
     (⟨0, by decide⟩, true), (⟨1, by decide⟩, false), (⟨2, by decide⟩, true)] := by
  let path := LoopTorus.link.closedPath rfl
  exact (Occurrence.Word.ofPath_crossings path).trans (path.crossings_eq_of_source_slots _ (by
    rewrite [LoopTorus.link.closedPath_sources rfl]
    rfl))

/-- Reversal keeps the original cells and reverses their orientation and order. -/
private theorem reversed_crossings : word.reverse.crossings =
    [(⟨2, by decide⟩, false), (⟨1, by decide⟩, true), (⟨0, by decide⟩, false),
     (⟨2, by decide⟩, true), (⟨1, by decide⟩, false), (⟨0, by decide⟩, true)] := by
  rewrite [Turning.Seam.FaceWord.crossings_reverse, crossings]
  rfl

/-- The supplied original bank retains both transition and inverse caches. -/
private def bank := Occurrence.SeamBank.ofMatching LoopTorusMetric.originalMatching
  (fun face => LoopTorusMetric.originalMaps.get face) LoopTorusMetric.originalMaps_positive

/-- The actual original transport uses the very same bank for the converted face word. -/
private theorem transport :
    (Transport.ofPath bank (LoopTorus.link.closedPath rfl)).map =
      Occurrence.Word.matrix bank word :=
  Transport.ofPath_word_map bank (LoopTorus.link.closedPath rfl)

/-- Reversing the original face word reads the inverse of the same supplied bank product. -/
private theorem reverse_product : Occurrence.Word.matrix bank word.reverse =
    (Occurrence.Word.matrix bank word).inverse := Occurrence.Word.matrix_reverse bank word

/-- The original route and its exact reversal use the same bank to produce identity. -/
private theorem retrace_product : Occurrence.Word.matrix bank (word.append word.reverse) =
    Matrix2.Invertible.identity (by decide) := Occurrence.Word.matrix_retrace bank word

/-- Each reversed original cell reads the inverse cached for its original transition. -/
private theorem cached_inverse (cell : Fin LoopTorus.owner.internalEdges.length) :
    bank.map cell true = (bank.map cell false).inverse := bank.map_reverse cell

end LoopTorusOccurrenceWord

namespace LoopTorusRefinementCenterDefect

open TestPurelib.Topology.Surface
open TestPurelib.Geometry.LoopTorusMetric
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Topology.Surface.Triangulation (LinkOrder)
open Purelib.Topology.Surface.Triangulation.OccurrenceRefinement (center orderVector)

/-- The original one-vertex torus retains its actual occurrence order. -/
private def orders (_ : Fin 1) : LinkOrder LoopTorus.owner := LoopTorus.order

/-- The original order has the checked occurrence link at its only vertex. -/
private theorem links (index : Fin 1) : LoopTorus.incidence.VertexLink index (orders index) := by
  have same : index = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ index.isLt))
  subst index
  exact LoopTorus.link

/-- The original cached faces supply the insertions and midpoint splits. -/
private def saved := Occurrence.Refinement.locals bank

/-- Both original faces have zero full lifted center contribution after refinement. -/
private theorem center_evaluation (face : Fin 2) :
    (Turning.Expression.vertexContribution
      (realization := (Occurrence.Refinement.realization LoopTorus.incidence orders links originalMatching saved).bank)
      (orders := orderVector LoopTorus.incidence orders)
      (center face)).evaluate
        (Occurrence.Refinement.commonParameter LoopTorus.incidence orders links originalMatching saved
          (by decide) originalMaps originalMaps_positive) = Lifted.zero (by decide) :=
  Occurrence.Refinement.vertexContribution_center_evaluate LoopTorus.incidence orders links originalMatching
    saved (by decide) originalMaps originalMaps_positive face

end LoopTorusRefinementCenterDefect

namespace LoopTorusRefinementFilling

open TestPurelib.Topology.Surface
open TestPurelib.Geometry.LoopTorusMetric
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Plane (Point)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Topology.Surface.Triangulation (LinkOrder)
open Purelib.Topology.Surface.Triangulation.OccurrenceRefinement
  (oldVertexLink oldVertexOrder targetIncidence vertex refinePath refinePath_closed_crossings)

/-- The only original vertex retains the six-crossing link. -/
private def orders (_ : Fin 1) : LinkOrder LoopTorus.owner := LoopTorus.order

/-- The supplied link belongs to the original vertex. -/
private theorem links (index : Fin 1) : LoopTorus.incidence.VertexLink index (orders index) := by
  have same : index = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ index.isLt))
  subst index
  exact LoopTorus.link

/-- The target uses the original saved local subdivisions. -/
private def saved := Occurrence.Refinement.locals bank

/-- The positive common parameter inherited by all target faces. -/
private def common := Occurrence.Refinement.commonParameter LoopTorus.incidence orders links originalMatching saved
  (by decide) originalMaps originalMaps_positive

/-- The original matching supplies its original seam maps. -/
private def sourceBank := Occurrence.SeamBank.ofMatching originalMatching
  (fun face => originalMaps.get face) originalMaps_positive

/-- The target seam bank uses the actual refined matching and inherited parameter maps. -/
private def targetBank := Occurrence.SeamBank.ofMatching
  (Occurrence.Refinement.matching LoopTorus.incidence originalMatching saved)
  (fun face => common.maps.get face) common.factor_positive

/-- The original link's actual expanded old-vertex link. -/
private theorem targetLink :
    (targetIncidence LoopTorus.incidence).VertexLink (vertex LoopTorus.owner 0)
      (oldVertexOrder LoopTorus.incidence (orders 0)) :=
  oldVertexLink LoopTorus.incidence (orders 0) 0 (links 0)

/-- The original edge supplies a nonzero vector in the original first chart. -/
private def vector : Point Rational :=
  (originalMatching.bank.get LoopTorus.link.first.face).triangle.edgeVectorAt LoopTorus.link.first.position

/-- The chosen original edge is nonzero. -/
private theorem vector_nonzero : vector ≠ ⟨0, 0⟩ :=
  (originalMatching.bank.get LoopTorus.link.first.face).triangle.edgeVectorAt_nonzero LoopTorus.link.first.position

/-- The supplied original star uses its actual six-crossing transport and original vector. -/
private def sourceStar := Star.ofInverse originalMatching (by decide)
  originalMaps originalMaps_positive (links 0) rfl sourceBank
  (Transport.ofPath sourceBank ((links 0).closedPath rfl)) vector vector_nonzero

/-- The actual expanded target star uses the same nonzero vector. -/
private def targetStar := Star.ofInverse
  (Occurrence.Refinement.matching LoopTorus.incidence originalMatching saved) (by decide)
  common.maps common.factor_positive targetLink rfl targetBank
  (Transport.ofPath targetBank (targetLink.closedPath rfl)) vector vector_nonzero

/-- The actual target and original supplied star fillings have the same complete lifted turn. -/
private theorem supplied_star_turn :
    (Occurrence.Filling.star targetLink rfl targetStar).turn =
      (Occurrence.Filling.star (links 0) rfl sourceStar).turn :=
  Occurrence.Refinement.oldStar_turn LoopTorus.incidence orders links originalMatching saved
    (by decide) originalMaps originalMaps_positive 0 rfl sourceBank sourceStar targetBank targetStar

/-- The target path keeps the exact ordered spoke and half-edge occurrences. -/
private theorem target_crossings :
    (targetLink.closedPath rfl).crossings =
      (refinePath LoopTorus.incidence ((links 0).closedPath rfl)).crossings :=
  (refinePath_closed_crossings LoopTorus.incidence (orders 0) 0 (links 0) rfl).symm

/-- The original six signed crossings remain in their original order. -/
private theorem original_crossings :
    ((links 0).closedPath rfl).crossings =
      [(⟨0, by decide⟩, false), (⟨1, by decide⟩, true), (⟨2, by decide⟩, false),
       (⟨0, by decide⟩, true), (⟨1, by decide⟩, false), (⟨2, by decide⟩, true)] := by
  apply ((links 0).closedPath rfl).crossings_eq_of_source_slots
  rewrite [(links 0).closedPath_sources rfl]
  rfl

/-- The exact expanded target path and original path use the same cached seam product. -/
private theorem star_matrix :
    (Transport.ofPath
      (Occurrence.SeamBank.ofMatching (Occurrence.Refinement.matching LoopTorus.incidence originalMatching saved)
        (Occurrence.Refinement.targetMap (fun face => originalMaps.get face))
        (Occurrence.Refinement.targetMap_positive (fun face => originalMaps.get face) originalMaps_positive))
      (targetLink.closedPath rfl)).map =
    (Transport.ofPath sourceBank ((links 0).closedPath rfl)).map :=
  Occurrence.Refinement.oldStar_matrix LoopTorus.incidence originalMatching saved
    (fun face => originalMaps.get face) originalMaps_positive (links 0) rfl

end LoopTorusRefinementFilling

namespace LoopTorusRefinementFillingComparison

open TestPurelib.Topology.Surface
open TestPurelib.Geometry.LoopTorusMetric
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Topology.Surface.Triangulation (LinkOrder)
open Purelib.Topology.Surface.Triangulation.OccurrenceRefinement (refinePath)

/-- The original torus order is retained at its original vertex. -/
private def orders (_ : Fin 1) : LinkOrder LoopTorus.owner := LoopTorus.order

/-- The original order retains its original incidence link. -/
private theorem links (index : Fin 1) : LoopTorus.incidence.VertexLink index (orders index) := by
  have same : index = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ index.isLt))
  subst index
  exact LoopTorus.link

/-- The source bank uses the original matching and parameter maps. -/
private def sourceBank := Occurrence.SeamBank.ofMatching originalMatching
  (fun face => originalMaps.get face) originalMaps_positive

/-- The supplied original star retains the closed torus link and its scan. -/
private def suppliedStar := Occurrence.Filling.star LoopTorus.link rfl
  (Star.ofLink originalMatching (by decide) originalMaps originalMaps_positive
    LoopTorus.link rfl sourceBank
    (Transport.ofPath sourceBank (LoopTorus.link.closedPath rfl)) Direction.one)

/-- The supplied filling retains the original star followed by its reversed occurrence. -/
private def supplied := Occurrence.Filling.append suppliedStar (.reverse suppliedStar)

/-- Both signed supplied occurrences retain their full lift through the actual subdivision. -/
private theorem supplied_turn :
    (liftFilling LoopTorus.incidence orders links originalMatching (locals bank) (by decide)
      originalMaps originalMaps_positive sourceBank Direction.one Direction.one Direction.one supplied).turn =
      supplied.turn :=
  liftFilling_turn LoopTorus.incidence orders links originalMatching (locals bank) (by decide)
    originalMaps originalMaps_positive sourceBank Direction.one Direction.one Direction.one supplied

/-- The same supplied link's original six-crossing path retains its independently compared seam product. -/
private theorem supplied_path_matrix :
    (Transport.ofPath
      (Occurrence.SeamBank.ofMatching (matching LoopTorus.incidence originalMatching (locals bank))
        (targetMap (fun face => originalMaps.get face))
        (targetMap_positive (fun face => originalMaps.get face) originalMaps_positive))
      (refinePath LoopTorus.incidence (LoopTorus.link.closedPath rfl))).map =
    (Transport.ofPath sourceBank (LoopTorus.link.closedPath rfl)).map :=
  matrix_eq LoopTorus.incidence originalMatching (locals bank)
    (fun face => originalMaps.get face) originalMaps_positive (LoopTorus.link.closedPath rfl)

/-- The supplied signed filling and its original loop retain both independent comparisons. -/
private theorem supplied_comparison :
    (liftFilling LoopTorus.incidence orders links originalMatching (locals bank) (by decide)
      originalMaps originalMaps_positive sourceBank Direction.one Direction.one Direction.one supplied).turn =
      supplied.turn ∧
    (Transport.ofPath
      (Occurrence.SeamBank.ofMatching (matching LoopTorus.incidence originalMatching (locals bank))
        (targetMap (fun face => originalMaps.get face))
        (targetMap_positive (fun face => originalMaps.get face) originalMaps_positive))
      (refinePath LoopTorus.incidence (LoopTorus.link.closedPath rfl))).map =
    (Transport.ofPath sourceBank (LoopTorus.link.closedPath rfl)).map :=
  ⟨supplied_turn, supplied_path_matrix⟩

end LoopTorusRefinementFillingComparison

namespace LoopTorusRefinementFillingTransport

open TestPurelib.Topology.Surface
open TestPurelib.Geometry.LoopTorusMetric
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement
open Purelib.Geometry.Surfaces.Triangulation.Turning.Seam (FaceWord)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Topology.Surface.Triangulation (Incidence LinkOrder)
open Purelib.Topology.Surface.Triangulation.OccurrenceRefinement
  (refinePath midpoint center interiorMidpointOrder centerOrder vertex oldVertexOrder)

/-- The original vertex retains the supplied loop-torus order. -/
private def orders (_ : Fin 1) : LinkOrder LoopTorus.owner := LoopTorus.order

/-- The retained order belongs to the original vertex. -/
private theorem links (index : Fin 1) : LoopTorus.incidence.VertexLink index (orders index) := by
  have same : index = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ index.isLt))
  subst index
  exact LoopTorus.link

/-- The common parameter is inherited from the original torus maps. -/
private def common := commonParameter LoopTorus.incidence orders links originalMatching
  (locals bank) (by decide) originalMaps originalMaps_positive

/-- The source bank retains the original matching. -/
private def sourceBank := Occurrence.SeamBank.ofMatching originalMatching
  (fun face => originalMaps.get face) originalMaps_positive

/-- The target bank is the actual refined matching and inherited maps. -/
private def targetBank := Occurrence.SeamBank.ofMatching
  (matching LoopTorus.incidence originalMatching (locals bank))
  (fun face => common.maps.get face) common.factor_positive

/-- The original loop includes all six signed occurrences of the original link. -/
private def route := Occurrence.Word.ofPath (LoopTorus.link.closedPath rfl)

/-- A supplied filling retains that original route followed by its reversal. -/
private def supplied : Occurrence.Filling (positive := by decide) sourceBank (route.append route.reverse) :=
  .retrace route

/-- The original boundary relation cancels that same supplied route. -/
private def sourceRelation : Occurrence.Word.Homotopy (route.append route.reverse)
    (.nil LoopTorus.link.first.face) := .cancel route

/-- The supplied boundary constructor consumes the actual original cancellation. -/
private def suppliedBoundary : Occurrence.Filling (positive := by decide) sourceBank
    (.nil LoopTorus.link.first.face) :=
  .boundary supplied sourceRelation

/-- Transport the actual supplied retrace and its original boundary relation. -/
private def transportedSuppliedBoundary := liftFilling LoopTorus.incidence orders links originalMatching
  (locals bank) (by decide) originalMaps originalMaps_positive sourceBank Direction.one Direction.one Direction.one
  suppliedBoundary

/-- The transported supplied retrace boundary retains no star readings. -/
private theorem transportedSuppliedBoundary_stars : transportedSuppliedBoundary.starReadings = [] := by
  change (liftFilling LoopTorus.incidence orders links originalMatching (locals bank) (by decide)
    originalMaps originalMaps_positive sourceBank Direction.one Direction.one Direction.one
    (.boundary (.retrace route) sourceRelation)).starReadings = []
  rewrite (config := {transparency := .default})
    [liftFilling_boundary_starReadings, liftFilling_retrace_starReadings]
  rfl

/-- The original cancellation lifts to a target relation for either actual half choice. -/
private def liftedBoundary (second : Bool) :=
  liftHomotopy LoopTorus.incidence second sourceRelation

/-- The target filling uses the actual lifted route and the lifted boundary derivation. -/
private def transportedBoundary (second : Bool) :
    Occurrence.Filling (positive := by decide) targetBank
      (liftWord LoopTorus.incidence second (.nil LoopTorus.link.first.face)) :=
  .boundary (.boundary (.retrace (liftWord LoopTorus.incidence second route))
    (FaceWord.Homotopy.of_eq (liftWord_retrace LoopTorus.incidence second route)).symm)
    (liftedBoundary second)

/-- Reversing the supplied route yields another actual lifted boundary relation. -/
private def reversedBoundary (second : Bool) :=
  liftHomotopy LoopTorus.incidence second (FaceWord.Homotopy.cancel route.reverse)

/-- The original and target retrace boundaries both retain no star occurrences. -/
private theorem boundary_occurrences (second : Bool) :
    suppliedBoundary.occurrences = [] ∧ (transportedBoundary second).occurrences = [] := ⟨rfl, rfl⟩

/-- The first signed crossing uses the original first two torus-link corners. -/
private def forward : Incidence.Crossing (owner := LoopTorus.owner) LoopTorus.incidence ⟨0, 0⟩ ⟨1, 2⟩ :=
  .ofSuccessor LoopTorus.incidence (by decide)

/-- The following crossing uses the opposite signed torus-link occurrence. -/
private def backward : Incidence.Crossing (owner := LoopTorus.owner) LoopTorus.incidence ⟨1, 2⟩ ⟨0, 2⟩ :=
  .ofSuccessor LoopTorus.incidence (by decide)

/-- The two original signed crossings each use the actual refined spoke and half. -/
private theorem signed_refined_crossings :
    forward.reversed = false ∧ backward.reversed = true := ⟨rfl, rfl⟩

/-- The concrete positive crossing factors through its actual refined vertex and half words. -/
private theorem forward_refined :
    Occurrence.Word.ofPath (refinePath LoopTorus.incidence (.cons forward (.nil ⟨1, 2⟩))) =
      (vertexWord LoopTorus.incidence ⟨0, 0⟩).append (crossingHalf LoopTorus.incidence forward) :=
  refineCrossing_eq LoopTorus.incidence forward

/-- The concrete negative crossing factors through its own actual refined words. -/
private theorem backward_refined :
    Occurrence.Word.ofPath (refinePath LoopTorus.incidence (.cons backward (.nil ⟨0, 2⟩))) =
      (vertexWord LoopTorus.incidence ⟨1, 2⟩).append (crossingHalf LoopTorus.incidence backward) :=
  refineCrossing_eq LoopTorus.incidence backward

/-- Each signed crossing has a real based retrace relation to its orientation-selected cell lift. -/
private def signed_based_relations :=
  (basedRefinedCrossing_lift LoopTorus.incidence forward,
   basedRefinedCrossing_lift LoopTorus.incidence backward)

/-- The complete original six-crossing path has an actual based refined-path relation. -/
private def loopPathRelation := basedRefinedPath_lift LoopTorus.incidence (LoopTorus.link.closedPath rfl)

/-- The whole path lift retains every original signed crossing in its original order. -/
private theorem loopPathLift_crossings :
    (orientedPathLift LoopTorus.incidence (LoopTorus.link.closedPath rfl)).crossings =
      ([(⟨0, by decide⟩, false), (⟨1, by decide⟩, true), (⟨2, by decide⟩, false),
        (⟨0, by decide⟩, true), (⟨1, by decide⟩, false), (⟨2, by decide⟩, true)] :
          List (Fin LoopTorus.owner.internalEdges.length × Bool)).flatMap
        (fun entry => (cellLift LoopTorus.incidence entry.1 entry.2 entry.2).crossings) := by
  have original : (LoopTorus.link.closedPath rfl).crossings =
      [(⟨0, by decide⟩, false), (⟨1, by decide⟩, true), (⟨2, by decide⟩, false),
       (⟨0, by decide⟩, true), (⟨1, by decide⟩, false), (⟨2, by decide⟩, true)] := by
    apply (LoopTorus.link.closedPath rfl).crossings_eq_of_source_slots
    rewrite [LoopTorus.link.closedPath_sources rfl]
    rfl
  exact (orientedPathLift_crossings LoopTorus.incidence _).trans
    (congrArg (fun entries => entries.flatMap
      (fun entry => (cellLift LoopTorus.incidence entry.1 entry.2 entry.2).crossings)) original)

/-- The first original cell supplies an actual filling for each occurrence orientation. -/
private def halfCorrection (reversed : Bool) := orientedHalfFilling LoopTorus.incidence orders links
  originalMatching (locals bank) (by decide) originalMaps originalMaps_positive ⟨0, by decide⟩ reversed
  Direction.one Direction.one Direction.one

/-- The forward occurrence uses only the actual fixed-half retrace. -/
private theorem forward_correction_occurrences : (halfCorrection false).occurrences = [] := rfl

/-- The opposite occurrence reverses the actual signed half-exchange star readings. -/
private theorem backward_correction_stars : (halfCorrection true).starReadings =
    (halfExchangeFilling LoopTorus.incidence orders links originalMatching (locals bank) (by decide)
      originalMaps originalMaps_positive ⟨0, by decide⟩ true Direction.one Direction.one
      Direction.one).starReadings.reverse.map
        (fun entry => (entry.1, !entry.2.1, entry.2.2)) := rfl

/-- The opposite correction retains the original cell midpoint and face center in order. -/
private theorem backward_correction_order : (halfCorrection true).starReadings =
    [(midpoint (.interior ⟨0, by decide⟩), false, interiorMidpointOrder LoopTorus.incidence ⟨0, by decide⟩),
     (center ⟨0, by decide⟩, false, centerOrder LoopTorus.incidence ⟨0, by decide⟩)] := rfl

/-- The actual original torus link has a refined-path to fixed-lift correction filling. -/
private def loopCorrection := refinedPathCorrection LoopTorus.incidence orders links originalMatching
  (locals bank) (by decide) originalMaps originalMaps_positive Direction.one Direction.one Direction.one
  (LoopTorus.link.closedPath rfl)

/-- The first two original torus crossings retain opposite orientations in their original order. -/
private def twoCrossings : Incidence.Path (owner := LoopTorus.owner) LoopTorus.incidence ⟨0, 0⟩ ⟨0, 2⟩ :=
  .cons forward (.cons backward (.nil ⟨0, 2⟩))

/-- The actual two-crossing correction retains exactly the opposite crossing's midpoint star. -/
private theorem twoCorrections_stars :
    (pathCorrection LoopTorus.incidence orders links originalMatching (locals bank) (by decide)
      originalMaps originalMaps_positive Direction.one Direction.one Direction.one twoCrossings).starReadings =
    [(midpoint (.interior ⟨1, by decide⟩), false, interiorMidpointOrder LoopTorus.incidence ⟨1, by decide⟩)] := by
  change (pathCorrection LoopTorus.incidence orders links originalMatching (locals bank) (by decide)
    originalMaps originalMaps_positive Direction.one Direction.one Direction.one
    (.cons forward (.cons backward (.nil ⟨0, 2⟩)))).starReadings = _
  rewrite (config := {transparency := .default})
    [pathCorrection_cons_starReadings, pathCorrection_cons_starReadings, pathCorrection_nil_starReadings,
    crossingCorrection_starReadings, crossingCorrection_starReadings]
  rfl

/-- The full supplied torus link keeps its correction stars in original crossing order. -/
private theorem loopCorrection_stars : loopCorrection.starReadings =
    [(midpoint (.interior ⟨1, by decide⟩), false, interiorMidpointOrder LoopTorus.incidence ⟨1, by decide⟩),
     (midpoint (.interior ⟨0, by decide⟩), false, interiorMidpointOrder LoopTorus.incidence ⟨0, by decide⟩),
     (center ⟨0, by decide⟩, false, centerOrder LoopTorus.incidence ⟨0, by decide⟩),
     (center ⟨1, by decide⟩, false, centerOrder LoopTorus.incidence ⟨1, by decide⟩),
     (midpoint (.interior ⟨2, by decide⟩), false, interiorMidpointOrder LoopTorus.incidence ⟨2, by decide⟩)] := by
  have original : (LoopTorus.link.closedPath rfl).crossings =
      [(⟨0, by decide⟩, false), (⟨1, by decide⟩, true), (⟨2, by decide⟩, false),
       (⟨0, by decide⟩, true), (⟨1, by decide⟩, false), (⟨2, by decide⟩, true)] := by
    apply (LoopTorus.link.closedPath rfl).crossings_eq_of_source_slots
    rewrite [LoopTorus.link.closedPath_sources rfl]
    rfl
  change (refinedPathCorrection LoopTorus.incidence orders links originalMatching (locals bank) (by decide)
    originalMaps originalMaps_positive Direction.one Direction.one Direction.one
    (LoopTorus.link.closedPath rfl)).starReadings = _
  rewrite (config := {transparency := .default})
    [refinedPathCorrection_starReadings, pathCorrection_starReadings, original]
  rfl

/-- The original star retains its own closed-link transport and independent scans. -/
private def suppliedStarCache := Star.ofLink originalMatching (by decide)
  originalMaps originalMaps_positive LoopTorus.link rfl sourceBank
  (Transport.ofPath sourceBank (LoopTorus.link.closedPath rfl)) Direction.one

/-- The original inverse link word is the boundary of the supplied original star. -/
private def starWord := (Occurrence.Word.ofPath (LoopTorus.link.closedPath rfl)).reverse

/-- This is the original supplied occurrence filling, including its original star cache. -/
private def suppliedStar : Occurrence.Filling (positive := by decide) sourceBank starWord :=
  .star LoopTorus.link rfl suppliedStarCache

/-- The supplied filling retains the original star and its opposite orientation. -/
private def signedSupplied : Occurrence.Filling (positive := by decide) sourceBank
    (starWord.append starWord.reverse) := .append suppliedStar (.reverse suppliedStar)

/-- The supplied boundary case keeps the same signed original filling. -/
private def suppliedStarBoundary : Occurrence.Filling (positive := by decide) sourceBank
    (starWord.append starWord.reverse) := .boundary signedSupplied (.refl _)

/-- Transport the actual supplied star, opposite star and boundary constructors. -/
private def transportedSupplied := liftFilling LoopTorus.incidence orders links originalMatching
  (locals bank) (by decide) originalMaps originalMaps_positive sourceBank Direction.one Direction.one Direction.one
  suppliedStarBoundary

/-- The original positive star gives its actual old-vertex star followed by ordered corrections. -/
private theorem transportedStar_readings :
    (liftFilling LoopTorus.incidence orders links originalMatching (locals bank) (by decide)
      originalMaps originalMaps_positive sourceBank Direction.one Direction.one Direction.one
      suppliedStar).starReadings =
    [(vertex LoopTorus.owner 0, false, oldVertexOrder LoopTorus.incidence LoopTorus.order),
     (midpoint (.interior ⟨1, by decide⟩), false, interiorMidpointOrder LoopTorus.incidence ⟨1, by decide⟩),
     (midpoint (.interior ⟨0, by decide⟩), false, interiorMidpointOrder LoopTorus.incidence ⟨0, by decide⟩),
     (center ⟨0, by decide⟩, false, centerOrder LoopTorus.incidence ⟨0, by decide⟩),
     (center ⟨1, by decide⟩, false, centerOrder LoopTorus.incidence ⟨1, by decide⟩),
     (midpoint (.interior ⟨2, by decide⟩), false, interiorMidpointOrder LoopTorus.incidence ⟨2, by decide⟩)] := by
  change (liftFilling LoopTorus.incidence orders links originalMatching (locals bank) (by decide)
    originalMaps originalMaps_positive sourceBank Direction.one Direction.one Direction.one
    (.star LoopTorus.link rfl suppliedStarCache)).starReadings = _
  rewrite (config := {transparency := .default}) [liftFilling_starReadings, oldStarLift_starReadings]
  change [_] ++ loopCorrection.starReadings = _
  rewrite [loopCorrection_stars]
  rfl

/-- The actual supplied opposite and boundary constructors preserve signed star order. -/
private theorem transportedSupplied_stars :
    transportedSupplied.starReadings =
      (liftFilling LoopTorus.incidence orders links originalMatching (locals bank) (by decide)
        originalMaps originalMaps_positive sourceBank Direction.one Direction.one Direction.one
        suppliedStar).starReadings ++
      (liftFilling LoopTorus.incidence orders links originalMatching (locals bank) (by decide)
        originalMaps originalMaps_positive sourceBank Direction.one Direction.one Direction.one
        suppliedStar).starReadings.reverse.map
          (fun entry => (entry.1, !entry.2.1, entry.2.2)) := by
  change (liftFilling LoopTorus.incidence orders links originalMatching (locals bank) (by decide)
    originalMaps originalMaps_positive sourceBank Direction.one Direction.one Direction.one
    (.boundary (.append suppliedStar (.reverse suppliedStar)) (.refl _))).starReadings = _
  rewrite (config := {transparency := .default})
    [liftFilling_boundary_starReadings, liftFilling_append_starReadings, liftFilling_reverse_starReadings]
  rfl

end LoopTorusRefinementFillingTransport

namespace LoopTorusRefinementFillingTurn

open TestPurelib.Topology.Surface
open TestPurelib.Geometry.LoopTorusMetric
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Topology.Surface.Triangulation (LinkOrder)

/-- The original loop-torus vertex retains its own link order. -/
private def orders (_ : Fin 1) : LinkOrder LoopTorus.owner := LoopTorus.order

/-- The retained order is the actual original vertex link. -/
private theorem links (index : Fin 1) : LoopTorus.incidence.VertexLink index (orders index) := by
  have same : index = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ index.isLt))
  subst index
  exact LoopTorus.link

/-- Every original interior cell and either orientation has zero correction turn. -/
private theorem signed_cell (cell : Fin LoopTorus.owner.internalEdges.length) (reversed : Bool) :
    (orientedHalfFilling LoopTorus.incidence orders links originalMatching (locals bank) (by decide)
      originalMaps originalMaps_positive cell reversed Direction.one Direction.one Direction.one).turn =
      Lifted.zero (by decide) :=
  orientedHalfFilling_turn LoopTorus.incidence orders links originalMatching (locals bank) (by decide)
    originalMaps originalMaps_positive cell reversed Direction.one Direction.one Direction.one

/-- The original six-crossing torus link's actual refined correction has zero turn. -/
private theorem loop_correction :
    (refinedPathCorrection LoopTorus.incidence orders links originalMatching (locals bank) (by decide)
      originalMaps originalMaps_positive Direction.one Direction.one Direction.one
      (LoopTorus.link.closedPath rfl)).turn = Lifted.zero (by decide) :=
  refinedPathCorrection_turn LoopTorus.incidence orders links originalMatching (locals bank) (by decide)
    originalMaps originalMaps_positive Direction.one Direction.one Direction.one (LoopTorus.link.closedPath rfl)

end LoopTorusRefinementFillingTurn

namespace LoopTorusRefinementHalfExchange

open TestPurelib.Topology.Surface
open TestPurelib.Geometry.LoopTorusMetric
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Topology.Surface.Triangulation (LinkOrder)
open Purelib.Topology.Surface.Triangulation.OccurrenceRefinement
  (center midpoint centerOrder interiorMidpointOrder)

/-- The original vertex keeps its supplied order. -/
private def orders (_ : Fin 1) : LinkOrder LoopTorus.owner := LoopTorus.order

/-- The original order is the actual loop-torus link. -/
private theorem links (index : Fin 1) : LoopTorus.incidence.VertexLink index (orders index) := by
  have same : index = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ index.isLt))
  subst index
  exact LoopTorus.link

/-- Both signed directions use the original first interior cell. -/
private def exchange (reversed : Bool) :=
  Occurrence.Refinement.halfExchange LoopTorus.incidence ⟨0, by decide⟩ reversed

/-- The first interior midpoint retains its actual four-corner star scan. -/
private def midpointStar := Occurrence.Refinement.midpointStar LoopTorus.incidence orders links
  originalMatching (Occurrence.Refinement.locals bank) (by decide) originalMaps originalMaps_positive
  ⟨0, by decide⟩ Direction.one

/-- The first original face retains its actual six-corner center scan. -/
private def centerStar := Occurrence.Refinement.centerStar LoopTorus.incidence orders links
  originalMatching (Occurrence.Refinement.locals bank) (by decide) originalMaps originalMaps_positive
  ⟨0, by decide⟩ Direction.one

/-- The midpoint cycle retains the actual interior midpoint as its positive star occurrence. -/
private theorem midpoint_occurrence :
    (Occurrence.Refinement.midpointCycleFilling LoopTorus.incidence orders links
      originalMatching (Occurrence.Refinement.locals bank) (by decide) originalMaps originalMaps_positive
      ⟨0, by decide⟩ Direction.one).occurrences = [(midpoint (.interior ⟨0, by decide⟩), false)] := rfl

/-- The center correction retains the original face center as its positive star occurrence. -/
private theorem center_occurrence :
    (Occurrence.Refinement.centerCycleFilling LoopTorus.incidence orders links
      originalMatching (Occurrence.Refinement.locals bank) (by decide) originalMaps originalMaps_positive
      ⟨0, by decide⟩ Direction.one).occurrences = [(center ⟨0, by decide⟩, false)] := rfl

/-- The first original face's position-one connector cancels by the constructed relation. -/
private def connectorOne := Occurrence.Refinement.connectorTurn_one LoopTorus.incidence ⟨0, by decide⟩

/-- The first original face's position-two connector cancels by the constructed relation. -/
private def connectorTwo := Occurrence.Refinement.connectorTurn_two LoopTorus.incidence ⟨0, by decide⟩

/-- Both original orientations have an actual filling of their exact half-choice exchange. -/
private def exchangeFilling (reversed : Bool) := Occurrence.Refinement.halfExchangeFilling
  LoopTorus.incidence orders links originalMatching (Occurrence.Refinement.locals bank)
  (by decide) originalMaps originalMaps_positive ⟨0, by decide⟩ reversed Direction.one Direction.one Direction.one

/-- The same construction consumes any of the three original interior cells. -/
private def cellFilling (cell : Fin LoopTorus.owner.internalEdges.length) (reversed : Bool) :=
  Occurrence.Refinement.halfExchangeFilling LoopTorus.incidence orders links originalMatching
    (Occurrence.Refinement.locals bank) (by decide) originalMaps originalMaps_positive cell reversed
    Direction.one Direction.one Direction.one

/-- The forward cell encloses its midpoint, then the original first face's center. -/
private theorem forward_stars : (exchangeFilling false).starReadings =
    [(midpoint (.interior ⟨0, by decide⟩), false, interiorMidpointOrder LoopTorus.incidence ⟨0, by decide⟩),
     (center ⟨0, by decide⟩, false, centerOrder LoopTorus.incidence ⟨0, by decide⟩)] := by
  rfl

/-- The reverse cell reverses the same ordered stars and their signs. -/
private theorem backward_stars : (exchangeFilling true).starReadings =
    [(center ⟨0, by decide⟩, true, centerOrder LoopTorus.incidence ⟨0, by decide⟩),
     (midpoint (.interior ⟨0, by decide⟩), true, interiorMidpointOrder LoopTorus.incidence ⟨0, by decide⟩)] := by
  rfl

/-- The second cell's nonzero connector positions retain only its midpoint star. -/
private theorem second_cell_stars : (cellFilling ⟨1, by decide⟩ false).starReadings =
    [(midpoint (.interior ⟨1, by decide⟩), false, interiorMidpointOrder LoopTorus.incidence ⟨1, by decide⟩)] := rfl

/-- The third cell puts its target center correction before its midpoint. -/
private theorem third_cell_stars : (cellFilling ⟨2, by decide⟩ false).starReadings =
    [(center ⟨1, by decide⟩, false, centerOrder LoopTorus.incidence ⟨1, by decide⟩),
     (midpoint (.interior ⟨2, by decide⟩), false, interiorMidpointOrder LoopTorus.incidence ⟨2, by decide⟩)] := rfl

/-- Reversing the third cell reverses the same actual center and midpoint occurrences. -/
private theorem third_cell_reverse_stars : (cellFilling ⟨2, by decide⟩ true).starReadings =
    [(midpoint (.interior ⟨2, by decide⟩), true, interiorMidpointOrder LoopTorus.incidence ⟨2, by decide⟩),
     (center ⟨1, by decide⟩, true, centerOrder LoopTorus.incidence ⟨1, by decide⟩)] := rfl

/-- The forward construction supplies an explicit homotopy from its genuine star boundary. -/
private def forward_relation := Occurrence.Refinement.forwardBoundary_homotopy
  LoopTorus.incidence ⟨0, by decide⟩

/-- The reversed construction supplies its own explicit boundary homotopy. -/
private def backward_relation := Occurrence.Refinement.backwardBoundary_homotopy
  LoopTorus.incidence ⟨0, by decide⟩

end LoopTorusRefinementHalfExchange

namespace LoopTorusRefinementMidpointDefect

open TestPurelib.Topology.Surface
open Purelib.Topology.Surface.Triangulation (LinkOrder)
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Surfaces.Triangulation

/-- The original vertex retains its original cyclic order. -/
private def orders (_ : Fin 1) : LinkOrder LoopTorus.owner := LoopTorus.order

/-- The original order is the checked link at the sole vertex. -/
private theorem links (index : Fin 1) : LoopTorus.incidence.VertexLink index (orders index) := by
  have eq : index = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ index.isLt))
  subst index
  exact LoopTorus.link

/-- Save the actual local insertions and edge splits. -/
private def saved := Occurrence.Refinement.locals LoopTorusMetric.bank

/-- Each actual original edge-cell midpoint has zero ordinary lifted contribution. -/
private theorem midpoint_zero (index : Fin LoopTorus.owner.internalEdges.length) :
    (Turning.Expression.vertexContribution
      (realization := (Occurrence.Refinement.realization LoopTorus.incidence orders links
        LoopTorusMetric.originalMatching saved).bank)
      (orders := OccurrenceRefinement.orderVector LoopTorus.incidence orders)
      (OccurrenceRefinement.midpoint (.interior index))).evaluate
      (Occurrence.Refinement.commonParameter LoopTorus.incidence orders links LoopTorusMetric.originalMatching
        saved (by decide) LoopTorusMetric.originalMaps LoopTorusMetric.originalMaps_positive) =
    Lifted.zero (by decide) :=
  Occurrence.Refinement.vertexContribution_interiorMidpoint_evaluate LoopTorus.incidence orders links
    LoopTorusMetric.originalMatching saved (by decide) LoopTorusMetric.originalMaps
    LoopTorusMetric.originalMaps_positive index

end LoopTorusRefinementMidpointDefect

namespace LoopTorusRefinementSeam

open TestPurelib.Topology.Surface
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Surfaces.Triangulation.Occurrence.SeamPath (Transport)
open Purelib.Topology.Surface.Triangulation (Corner Incidence)
open Purelib.Topology.Surface.Triangulation.OccurrenceRefinement (refinePath triangulation)

/-- The original matching supplies the original cached crossing transitions. -/
private def originalBank := Occurrence.SeamBank.ofMatching LoopTorusMetric.originalMatching
  (fun face => LoopTorusMetric.originalMaps.get face) LoopTorusMetric.originalMaps_positive

/-- Both target transitions and inverses use the same actual local subdivision family. -/
private def saved := Occurrence.Refinement.locals LoopTorusMetric.originalMatching.bank

/-- The target bank retains the refined matching and inherited original maps. -/
private def targetBank := Occurrence.SeamBank.ofMatching
  (Occurrence.Refinement.matching LoopTorus.incidence LoopTorusMetric.originalMatching saved)
  (Occurrence.Refinement.targetMap (fun face => LoopTorusMetric.originalMaps.get face))
  (Occurrence.Refinement.targetMap_positive (fun face => LoopTorusMetric.originalMaps.get face)
    LoopTorusMetric.originalMaps_positive)

/-- The original path product reads the six actual signed original crossings. -/
private theorem original_product :
    (Transport.ofPath originalBank (LoopTorus.link.closedPath rfl)).map =
      Occurrence.SeamPath.crossingsMatrix originalBank
        [(⟨0, by decide⟩, false), (⟨1, by decide⟩, true), (⟨2, by decide⟩, false),
         (⟨0, by decide⟩, true), (⟨1, by decide⟩, false), (⟨2, by decide⟩, true)] := by
  let path := LoopTorus.link.closedPath rfl
  have entries := path.crossings_eq_of_source_slots
    ([(⟨0, by decide⟩, false), (⟨1, by decide⟩, true), (⟨2, by decide⟩, false),
      (⟨0, by decide⟩, true), (⟨1, by decide⟩, false), (⟨2, by decide⟩, true)] :
      List (Fin LoopTorus.owner.internalEdges.length × Bool)) (by
        rewrite [LoopTorus.link.closedPath_sources rfl]
        rfl)
  exact (Transport.ofPath originalBank path).map_eq.trans
    ((Occurrence.SeamPath.matrix_crossings originalBank path).trans
      (congrArg (Occurrence.SeamPath.crossingsMatrix originalBank) entries))

/-- The target path reads its twelve actual spoke and half-edge transitions in order. -/
private theorem target_product :
    (Transport.ofPath targetBank
      (refinePath LoopTorus.incidence (LoopTorus.link.closedPath rfl))).map =
    Occurrence.SeamPath.crossingsMatrix targetBank
      [(⟨6, by decide⟩, false), (⟨0, by decide⟩, false), (⟨16, by decide⟩, false),
       (⟨3, by decide⟩, true), (⟨10, by decide⟩, false), (⟨4, by decide⟩, false),
       (⟨14, by decide⟩, false), (⟨1, by decide⟩, true), (⟨8, by decide⟩, false),
       (⟨2, by decide⟩, false), (⟨12, by decide⟩, false), (⟨5, by decide⟩, true)] := by
  let path := refinePath LoopTorus.incidence (LoopTorus.link.closedPath rfl)
  have entries := path.crossings_eq_of_source_slots
    ([(⟨6, by decide⟩, false), (⟨0, by decide⟩, false), (⟨16, by decide⟩, false),
       (⟨3, by decide⟩, true), (⟨10, by decide⟩, false), (⟨4, by decide⟩, false),
       (⟨14, by decide⟩, false), (⟨1, by decide⟩, true), (⟨8, by decide⟩, false),
       (⟨2, by decide⟩, false), (⟨12, by decide⟩, false), (⟨5, by decide⟩, true)] :
      List (Fin (triangulation LoopTorus.incidence).internalEdges.length × Bool)) (by
        rewrite (config := {transparency := .default})
          [Purelib.Topology.Surface.Triangulation.OccurrenceRefinement.refinePath_sources,
            LoopTorus.link.closedPath_sources]
        rfl)
  exact (Transport.ofPath targetBank path).map_eq.trans
    ((Occurrence.SeamPath.matrix_crossings targetBank path).trans
      (congrArg (Occurrence.SeamPath.crossingsMatrix targetBank) entries))

/-- A proved local frame identification would compare these two retained torus products. -/
private theorem comparison
    (agreement : ∀ {first next : Corner LoopTorus.owner}
      (crossing : Incidence.Crossing LoopTorus.incidence first next),
      Occurrence.Refinement.CrossingAgreement LoopTorus.incidence LoopTorusMetric.originalMatching saved
        (fun face => LoopTorusMetric.originalMaps.get face) LoopTorusMetric.originalMaps_positive crossing) :
    Occurrence.SeamPath.crossingsMatrix targetBank
      [(⟨6, by decide⟩, false), (⟨0, by decide⟩, false), (⟨16, by decide⟩, false),
       (⟨3, by decide⟩, true), (⟨10, by decide⟩, false), (⟨4, by decide⟩, false),
       (⟨14, by decide⟩, false), (⟨1, by decide⟩, true), (⟨8, by decide⟩, false),
       (⟨2, by decide⟩, false), (⟨12, by decide⟩, false), (⟨5, by decide⟩, true)] =
    Occurrence.SeamPath.crossingsMatrix originalBank
      [(⟨0, by decide⟩, false), (⟨1, by decide⟩, true), (⟨2, by decide⟩, false),
       (⟨0, by decide⟩, true), (⟨1, by decide⟩, false), (⟨2, by decide⟩, true)] := by
  exact target_product.symm.trans
    ((Occurrence.Refinement.matrix_eq_of_crossings LoopTorus.incidence LoopTorusMetric.originalMatching saved
      (fun face => LoopTorusMetric.originalMaps.get face) LoopTorusMetric.originalMaps_positive agreement
      (LoopTorus.link.closedPath rfl)).trans original_product)

/-- The actual source and child frame identities suffice for the torus comparison. -/
private theorem comparison_of_frames
    (frames : ∀ {first next : Corner LoopTorus.owner} (crossing : Incidence.Crossing LoopTorus.incidence first next),
      Occurrence.Refinement.FrameAgreement LoopTorus.incidence LoopTorusMetric.originalMatching saved
        (fun face => LoopTorusMetric.originalMaps.get face) LoopTorusMetric.originalMaps_positive crossing) :
    (Transport.ofPath targetBank
      (refinePath LoopTorus.incidence (LoopTorus.link.closedPath rfl))).map =
    (Transport.ofPath originalBank (LoopTorus.link.closedPath rfl)).map :=
  Occurrence.Refinement.matrix_eq_of_crossings LoopTorus.incidence LoopTorusMetric.originalMatching saved
    (fun face => LoopTorusMetric.originalMaps.get face) LoopTorusMetric.originalMaps_positive
    (fun crossing => Occurrence.Refinement.crossingAgreement_of_frames LoopTorus.incidence
      LoopTorusMetric.originalMatching saved (fun face => LoopTorusMetric.originalMaps.get face)
      LoopTorusMetric.originalMaps_positive crossing (frames crossing)) (LoopTorus.link.closedPath rfl)

end LoopTorusRefinementSeam

namespace LoopTorusRefinementSeamFrames

open TestPurelib.Topology.Surface
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Plane.Point.Vector (opposite)
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Topology.Surface.Triangulation.OccurrenceRefinement (child refinePath triangulation)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Surfaces.Triangulation.Occurrence.SeamPath (Transport)

private def saved := Occurrence.Refinement.locals LoopTorusMetric.originalMatching.bank

/-- The original matching supplies the original cached crossing transitions. -/
private def originalBank := Occurrence.SeamBank.ofMatching LoopTorusMetric.originalMatching
  (fun face => LoopTorusMetric.originalMaps.get face) LoopTorusMetric.originalMaps_positive

/-- The target bank retains the refined matching and inherited original maps. -/
private def targetBank := Occurrence.SeamBank.ofMatching
  (Occurrence.Refinement.matching LoopTorus.incidence LoopTorusMetric.originalMatching saved)
  (Occurrence.Refinement.targetMap (fun face => LoopTorusMetric.originalMaps.get face))
  (Occurrence.Refinement.targetMap_positive (fun face => LoopTorusMetric.originalMaps.get face)
    LoopTorusMetric.originalMaps_positive)

/-- The original path product reads the six actual signed original crossings. -/
private theorem original_product :
    (Transport.ofPath originalBank (LoopTorus.link.closedPath rfl)).map =
      Occurrence.SeamPath.crossingsMatrix originalBank
        [(⟨0, by decide⟩, false), (⟨1, by decide⟩, true), (⟨2, by decide⟩, false),
         (⟨0, by decide⟩, true), (⟨1, by decide⟩, false), (⟨2, by decide⟩, true)] := by
  let path := LoopTorus.link.closedPath rfl
  have entries := path.crossings_eq_of_source_slots
    ([(⟨0, by decide⟩, false), (⟨1, by decide⟩, true), (⟨2, by decide⟩, false),
      (⟨0, by decide⟩, true), (⟨1, by decide⟩, false), (⟨2, by decide⟩, true)] :
      List (Fin LoopTorus.owner.internalEdges.length × Bool)) (by
        rewrite [LoopTorus.link.closedPath_sources rfl]
        rfl)
  exact (Transport.ofPath originalBank path).map_eq.trans
    ((Occurrence.SeamPath.matrix_crossings originalBank path).trans
      (congrArg (Occurrence.SeamPath.crossingsMatrix originalBank) entries))

/-- The target path reads its twelve actual spoke and half-edge transitions in order. -/
private theorem target_product :
    (Transport.ofPath targetBank
      (refinePath LoopTorus.incidence (LoopTorus.link.closedPath rfl))).map =
    Occurrence.SeamPath.crossingsMatrix targetBank
      [(⟨6, by decide⟩, false), (⟨0, by decide⟩, false), (⟨16, by decide⟩, false),
       (⟨3, by decide⟩, true), (⟨10, by decide⟩, false), (⟨4, by decide⟩, false),
       (⟨14, by decide⟩, false), (⟨1, by decide⟩, true), (⟨8, by decide⟩, false),
       (⟨2, by decide⟩, false), (⟨12, by decide⟩, false), (⟨5, by decide⟩, true)] := by
  let path := refinePath LoopTorus.incidence (LoopTorus.link.closedPath rfl)
  have entries := path.crossings_eq_of_source_slots
    ([(⟨6, by decide⟩, false), (⟨0, by decide⟩, false), (⟨16, by decide⟩, false),
       (⟨3, by decide⟩, true), (⟨10, by decide⟩, false), (⟨4, by decide⟩, false),
       (⟨14, by decide⟩, false), (⟨1, by decide⟩, true), (⟨8, by decide⟩, false),
       (⟨2, by decide⟩, false), (⟨12, by decide⟩, false), (⟨5, by decide⟩, true)] :
      List (Fin (triangulation LoopTorus.incidence).internalEdges.length × Bool)) (by
        rewrite (config := {transparency := .default})
          [Purelib.Topology.Surface.Triangulation.OccurrenceRefinement.refinePath_sources,
            LoopTorus.link.closedPath_sources]
        rfl)
  exact (Transport.ofPath targetBank path).map_eq.trans
    ((Occurrence.SeamPath.matrix_crossings targetBank path).trans
      (congrArg (Occurrence.SeamPath.crossingsMatrix targetBank) entries))

/-- Each retained child half follows its actual original torus occurrence. -/
private theorem half_axis (corner : Corner LoopTorus.owner) (side : Fin 2) :
    ((Occurrence.Refinement.targetBank LoopTorus.incidence LoopTorusMetric.originalMatching.bank saved).get
      (child corner side)).triangle.edgeVectorAt 0 =
      ⟨(1 / 2 : Rational) * ((LoopTorusMetric.originalMatching.bank.get corner.face).triangle.edgeVectorAt
        corner.position).x, (1 / 2 : Rational) *
        ((LoopTorusMetric.originalMatching.bank.get corner.face).triangle.edgeVectorAt corner.position).y⟩ :=
  Occurrence.Refinement.targetBank_child_half_axis LoopTorus.incidence LoopTorusMetric.originalMatching.bank
    saved corner side

/-- The two actual child occurrences of a torus vertex spoke run in opposite directions. -/
private theorem spoke_axis (corner : Corner LoopTorus.owner) :
    ((Occurrence.Refinement.targetBank LoopTorus.incidence LoopTorusMetric.originalMatching.bank saved).get
      (child corner.previous 1)).triangle.edgeVectorAt 1 =
    opposite (((Occurrence.Refinement.targetBank LoopTorus.incidence LoopTorusMetric.originalMatching.bank saved).get
      (child corner 0)).triangle.edgeVectorAt 2) :=
  Occurrence.Refinement.targetBank_vertex_spoke_axis LoopTorus.incidence LoopTorusMetric.originalMatching.bank
    saved corner

/-- The actual ordered loop-torus path has the same product after refinement. -/
private theorem ordered_product :
    (Transport.ofPath
      (Occurrence.SeamBank.ofMatching
        (Occurrence.Refinement.matching LoopTorus.incidence LoopTorusMetric.originalMatching saved)
        (Occurrence.Refinement.targetMap (fun face => LoopTorusMetric.originalMaps.get face))
        (Occurrence.Refinement.targetMap_positive (fun face => LoopTorusMetric.originalMaps.get face)
          LoopTorusMetric.originalMaps_positive))
      (refinePath LoopTorus.incidence (LoopTorus.link.closedPath rfl))).map =
    (Transport.ofPath
      (Occurrence.SeamBank.ofMatching LoopTorusMetric.originalMatching
        (fun face => LoopTorusMetric.originalMaps.get face) LoopTorusMetric.originalMaps_positive)
      (LoopTorus.link.closedPath rfl)).map :=
  Occurrence.Refinement.matrix_eq LoopTorus.incidence LoopTorusMetric.originalMatching saved
    (fun face => LoopTorusMetric.originalMaps.get face) LoopTorusMetric.originalMaps_positive
    (LoopTorus.link.closedPath rfl)

/-- Both explicitly ordered signed crossing lists compute the same retained product. -/
private theorem signed_products :
    Occurrence.SeamPath.crossingsMatrix targetBank
      [(⟨6, by decide⟩, false), (⟨0, by decide⟩, false), (⟨16, by decide⟩, false),
       (⟨3, by decide⟩, true), (⟨10, by decide⟩, false), (⟨4, by decide⟩, false),
       (⟨14, by decide⟩, false), (⟨1, by decide⟩, true), (⟨8, by decide⟩, false),
       (⟨2, by decide⟩, false), (⟨12, by decide⟩, false), (⟨5, by decide⟩, true)] =
    Occurrence.SeamPath.crossingsMatrix originalBank
      [(⟨0, by decide⟩, false), (⟨1, by decide⟩, true), (⟨2, by decide⟩, false),
       (⟨0, by decide⟩, true), (⟨1, by decide⟩, false), (⟨2, by decide⟩, true)] :=
  target_product.symm.trans (ordered_product.trans original_product)

end LoopTorusRefinementSeamFrames

namespace LoopTorusRefinementStarBoundary

open TestPurelib.Topology.Surface
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement
open Purelib.Topology.Surface.Triangulation.OccurrenceRefinement (oldVertexLink oldVertexOrder targetIncidence vertex)
open Purelib.Geometry.Surfaces.Triangulation.Turning.Seam (FaceWord)

/-- The actual original closed occurrence word. -/
private def original := Occurrence.Word.ofPath (LoopTorus.link.closedPath rfl)

/-- The actual refined closed occurrence link at the old vertex. -/
private theorem targetLink :
    (targetIncidence LoopTorus.incidence).VertexLink (vertex LoopTorus.owner 0)
      (oldVertexOrder LoopTorus.incidence LoopTorus.order) :=
  oldVertexLink LoopTorus.incidence LoopTorus.order 0 LoopTorus.link

/-- The actual expanded boundary, before choosing a base route. -/
private def expanded := Occurrence.Word.ofPath (targetLink.closedPath rfl)

/-- Read signed entries from an ordered list of bounded cell occurrences. -/
private def count (index : Fin n) : List (Fin n × Bool) → Int
  | [] => 0
  | (cell, reversed) :: rest => (if cell = index then if reversed then -1 else 1 else 0) + count index rest

/-- A word's coefficient is read from precisely its ordered crossings. -/
private theorem coefficient_crossings {α : Sort u} {tag : α} {face : Fin n → Bool → Fin m}
    (index : Fin n) {first last : Fin m} (word : FaceWord tag face first last) :
    word.coefficient index = count index word.crossings := by
  induction word with
  | nil _ => rfl
  | cons cell reversed tail retained =>
    change _ + tail.coefficient index = _ + count index tail.crossings
    rw [retained]

/-- Every original cell occurs in each direction in the checked torus link. -/
private def explicitOriginal :
    Occurrence.Word LoopTorus.incidence LoopTorus.link.first.face LoopTorus.link.first.face :=
  .cons (⟨0, by decide⟩ : Fin LoopTorus.owner.internalEdges.length) false
    (.cons (⟨1, by decide⟩ : Fin LoopTorus.owner.internalEdges.length) true
      (.cons (⟨2, by decide⟩ : Fin LoopTorus.owner.internalEdges.length) false
        (.cons (⟨0, by decide⟩ : Fin LoopTorus.owner.internalEdges.length) true
          (.cons (⟨1, by decide⟩ : Fin LoopTorus.owner.internalEdges.length) false
            (.cons (⟨2, by decide⟩ : Fin LoopTorus.owner.internalEdges.length) true (.nil _))))))

/-- The explicit word is the very same checked original path. -/
private theorem original_eq : original = explicitOriginal := by
  apply FaceWord.ext_crossings
  change (Occurrence.Word.ofPath (LoopTorus.link.closedPath rfl)).crossings = _
  rw [Occurrence.Word.ofPath_crossings]
  apply (LoopTorus.link.closedPath rfl).crossings_eq_of_source_slots
  rw [LoopTorus.link.closedPath_sources rfl]
  rfl

/-- The first bank half of the first original cell remains an actual target cell. -/
private def tracked := halfCell LoopTorus.incidence ⟨0, by decide⟩ false

/-- The expanded link retains the oriented half chosen at each actual crossing. -/
private theorem expanded_crossings : expanded.crossings =
    [(spokeCell LoopTorus.incidence ⟨0, 0⟩ false, false), (halfCell LoopTorus.incidence ⟨0, by decide⟩ false, false),
     (spokeCell LoopTorus.incidence ⟨1, 2⟩ false, false), (halfCell LoopTorus.incidence ⟨1, by decide⟩ true, true),
     (spokeCell LoopTorus.incidence ⟨0, 2⟩ false, false), (halfCell LoopTorus.incidence ⟨2, by decide⟩ false, false),
     (spokeCell LoopTorus.incidence ⟨1, 1⟩ false, false), (halfCell LoopTorus.incidence ⟨0, by decide⟩ true, true),
     (spokeCell LoopTorus.incidence ⟨0, 1⟩ false, false), (halfCell LoopTorus.incidence ⟨1, by decide⟩ false, false),
     (spokeCell LoopTorus.incidence ⟨1, 0⟩ false, false),
     (halfCell LoopTorus.incidence ⟨2, by decide⟩ true, true)] := by
  change (Occurrence.Word.ofPath (targetLink.closedPath rfl)).crossings = _
  rw [Occurrence.Word.ofPath_crossings]
  apply (targetLink.closedPath rfl).crossings_eq_of_source_slots
  rw [targetLink.closedPath_sources rfl]
  rfl

/-- The actual expanded boundary crosses the tracked half with coefficient one. -/
private theorem expanded_coefficient : expanded.coefficient tracked = 1 := by
  rw [coefficient_crossings, expanded_crossings]
  decide

/-- The reverse of the original path in its actual opposite crossing order. -/
private def reversedOriginal :
    Occurrence.Word LoopTorus.incidence LoopTorus.link.first.face LoopTorus.link.first.face :=
  .cons (⟨2, by decide⟩ : Fin LoopTorus.owner.internalEdges.length) false
    (.cons (⟨1, by decide⟩ : Fin LoopTorus.owner.internalEdges.length) true
      (.cons (⟨0, by decide⟩ : Fin LoopTorus.owner.internalEdges.length) false
        (.cons (⟨2, by decide⟩ : Fin LoopTorus.owner.internalEdges.length) true
          (.cons (⟨1, by decide⟩ : Fin LoopTorus.owner.internalEdges.length) false
            (.cons (⟨0, by decide⟩ : Fin LoopTorus.owner.internalEdges.length) true (.nil _))))))

/-- The displayed reverse uses precisely the original signed occurrences. -/
private theorem original_reverse_eq : original.reverse = reversedOriginal := by
  rw [original_eq]
  apply FaceWord.ext_crossings
  rw [FaceWord.crossings_reverse]
  rfl

/-- The first-half lift of the original star boundary has coefficient zero. -/
private theorem first_coefficient :
    (liftWord LoopTorus.incidence false original.reverse).coefficient tracked = 0 := by
  rw [original_reverse_eq]
  decide

/-- The second-half lift of the original star boundary has coefficient zero. -/
private theorem second_coefficient :
    (liftWord LoopTorus.incidence true original.reverse).coefficient tracked = 0 := by
  rw [original_reverse_eq]
  decide

/-- Neither fixed half contributes to the tracked coefficient. -/
private theorem lifted_reverse_coefficient (second : Bool) :
    (liftWord LoopTorus.incidence second original.reverse).coefficient tracked = 0 := by
  cases second
  · exact first_coefficient
  · exact second_coefficient

/-- No retrace homotopy connects the lifted star to the expanded star on any base route.

The words retain the actual original and expanded occurrence paths. The
obstruction is the signed coefficient of the first half of cell zero.
-/
private theorem no_star_boundary (second : Bool)
    (route : Occurrence.Word (targetIncidence LoopTorus.incidence)
      (selectedChild LoopTorus.link.first.face) targetLink.first.face) :
    Occurrence.Word.Homotopy (liftWord LoopTorus.incidence second original.reverse)
      (route.append (expanded.reverse.append route.reverse)) → False := by
  intro relation
  have same := relation.coefficient_eq tracked
  rw [lifted_reverse_coefficient, FaceWord.coefficient_append, FaceWord.coefficient_append,
    FaceWord.coefficient_reverse, FaceWord.coefficient_reverse, expanded_coefficient] at same
  have impossible : (0 : Int) = -1 := by
    calc
      0 = route.coefficient tracked + (-1 + -route.coefficient tracked) := same
      _ = -1 := by ring1
  exact (by decide : (0 : Int) ≠ -1) impossible

end LoopTorusRefinementStarBoundary

namespace LoopTorusRefinementWordLift

open TestPurelib.Topology.Surface
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement
open Purelib.Topology.Surface.Triangulation.OccurrenceRefinement (parentFace)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

/-- Each selected target face retains its original loop-torus face. -/
private theorem selected_parent (face : Fin 2) :
    parentFace (selectedChild (owner := LoopTorus.owner) face) = face := selectedChild_parent face

/-- Each original torus corner selects its actual directed target spoke. -/
private theorem spoke_occurrence (corner : Purelib.Topology.Surface.Triangulation.Corner LoopTorus.owner)
    (midpoint : Bool) :
    (spokeWord LoopTorus.incidence corner midpoint).crossings =
      [(spokeCell LoopTorus.incidence corner midpoint, false)] :=
  spokeWord_crossings LoopTorus.incidence corner midpoint

/-- The original loop word retains its actual six signed paired cells. -/
private def originalWord := Occurrence.Word.ofPath (LoopTorus.link.closedPath rfl)

/-- The original loop word is lifted through the first actual bank-ordered halves. -/
private def liftedWord := liftWord LoopTorus.incidence false originalWord

/-- The second actual half of each original paired cell also gives a lifted loop word. -/
private def secondLiftedWord := liftWord LoopTorus.incidence true originalWord

/-- Lifting a concatenated torus word uses the same selected intermediate child. -/
private theorem lift_append :
    liftWord LoopTorus.incidence false (originalWord.append originalWord) =
      liftedWord.append liftedWord := liftWord_append LoopTorus.incidence false originalWord originalWord

/-- Reversing the original torus word reverses its actual lifted occurrences. -/
private theorem lift_reverse :
    liftWord LoopTorus.incidence false originalWord.reverse = liftedWord.reverse :=
  liftWord_reverse LoopTorus.incidence false originalWord

/-- The original torus subdivision supplies the target transition and inverse caches. -/
private def targetBank := Occurrence.SeamBank.ofMatching
  (matching LoopTorus.incidence LoopTorusMetric.originalMatching
    (locals LoopTorusMetric.originalMatching.bank))
  (targetMap (fun face => LoopTorusMetric.originalMaps.get face))
  (targetMap_positive (fun face => LoopTorusMetric.originalMaps.get face)
    LoopTorusMetric.originalMaps_positive)

/-- The lifted original route followed by its reversal has the target bank's identity product. -/
private theorem lift_retrace : Occurrence.Word.matrix targetBank
    (liftWord LoopTorus.incidence false (originalWord.append originalWord.reverse)) =
      Matrix2.Invertible.identity (by decide) := by
  rewrite [liftWord_retrace]
  exact Occurrence.Word.matrix_retrace targetBank liftedWord

/-- Each actual torus spoke reads the identity from the refined cached bank. -/
private theorem spoke_cached (corner : Purelib.Topology.Surface.Triangulation.Corner LoopTorus.owner)
    (midpoint reversed : Bool) :
    targetBank.map (spokeCell LoopTorus.incidence corner midpoint) reversed =
      Matrix2.Invertible.identity (by decide) :=
  spoke_map LoopTorus.incidence LoopTorusMetric.originalMatching (locals LoopTorusMetric.originalMatching.bank)
    (fun face => LoopTorusMetric.originalMaps.get face) LoopTorusMetric.originalMaps_positive corner midpoint reversed

/-- Either signed torus half reads the same original cached crossing map. -/
private theorem half_cached (cell : Fin LoopTorus.owner.internalEdges.length) (reversed second : Bool) :
    targetBank.map (halfCell LoopTorus.incidence cell second) reversed =
      (Occurrence.SeamBank.ofMatching LoopTorusMetric.originalMatching
        (fun face => LoopTorusMetric.originalMaps.get face) LoopTorusMetric.originalMaps_positive).map cell reversed :=
  half_map LoopTorus.incidence LoopTorusMetric.originalMatching (locals LoopTorusMetric.originalMatching.bank)
    (fun face => LoopTorusMetric.originalMaps.get face) LoopTorusMetric.originalMaps_positive cell reversed second

/-- The original loop reads its six actual signed cell occurrences in order. -/
private theorem original_crossings : originalWord.crossings =
    [(⟨0, by decide⟩, false), (⟨1, by decide⟩, true), (⟨2, by decide⟩, false),
     (⟨0, by decide⟩, true), (⟨1, by decide⟩, false), (⟨2, by decide⟩, true)] := by
  let path := LoopTorus.link.closedPath rfl
  exact (Occurrence.Word.ofPath_crossings path).trans (path.crossings_eq_of_source_slots _ (by
    rewrite [LoopTorus.link.closedPath_sources rfl]
    rfl))

/-- Both half choices retain the original torus cell replacements in signed order. -/
private theorem lifted_crossings (second : Bool) : (liftWord LoopTorus.incidence second originalWord).crossings =
    ([(⟨0, by decide⟩, false), (⟨1, by decide⟩, true), (⟨2, by decide⟩, false),
      (⟨0, by decide⟩, true), (⟨1, by decide⟩, false), (⟨2, by decide⟩, true)] :
      List (Fin LoopTorus.owner.internalEdges.length × Bool)).flatMap
        (fun entry => (cellLift LoopTorus.incidence entry.1 entry.2 second).crossings) := by
  rewrite [liftWord_crossings, original_crossings]
  rfl

/-- The first-half torus lift reads every actual refined cell and orientation in order. -/
private theorem first_target_crossings : liftedWord.crossings.map (fun entry => (entry.1.val, entry.2)) =
    [(0, false), (16, false), (17, false), (12, false), (12, true), (2, true), (9, false), (10, false),
     (11, false), (6, false), (6, true), (11, true), (4, false), (14, false), (15, false), (16, false),
     (17, false), (12, false), (12, true), (17, true), (16, true), (0, true), (6, true), (11, true),
     (10, true), (9, true), (2, false), (12, false), (12, true), (17, true), (16, true), (15, true),
     (14, true), (4, true), (11, false), (6, false)] := by decide

/-- The second-half torus lift reads its own actual refined cells and orientations in order. -/
private theorem second_target_crossings : secondLiftedWord.crossings.map (fun entry => (entry.1.val, entry.2)) =
    [(6, true), (11, true), (10, true), (9, true), (8, true), (1, false), (15, false), (16, false),
     (17, false), (12, false), (12, true), (17, true), (3, true), (10, false), (11, false), (6, false),
     (6, true), (5, false), (12, true), (17, true), (16, true), (15, true), (1, true), (8, false),
     (9, false), (10, false), (11, false), (6, false), (6, true), (11, true), (10, true), (3, false),
     (17, false), (12, false), (5, true), (6, false)] := by decide

/-- Either lifted torus word reads the same original transition and inverse caches. -/
private theorem lifted_matrix (second : Bool) :
    Occurrence.Word.matrix targetBank (liftWord LoopTorus.incidence second originalWord) =
      Occurrence.Word.matrix (Occurrence.SeamBank.ofMatching LoopTorusMetric.originalMatching
        (fun face => LoopTorusMetric.originalMaps.get face) LoopTorusMetric.originalMaps_positive) originalWord :=
  liftWord_matrix LoopTorus.incidence LoopTorusMetric.originalMatching (locals LoopTorusMetric.originalMatching.bank)
    (fun face => LoopTorusMetric.originalMaps.get face) LoopTorusMetric.originalMaps_positive second originalWord

end LoopTorusRefinementWordLift

namespace LoopTorusSeamTransport

open TestPurelib.Topology.Surface
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)

/-- The original closed path multiplies the six original cell maps in their checked order. -/
private theorem original_product (inputs : VectorData FaceData 2) (parameter : Rational)
    (matching : Occurrence.Matching LoopTorus.incidence inputs)
    (maps : ∀ face, Pair.ParameterMap Rational (inputs face).form.determinant parameter)
    (positive : ∀ face, 0 < (maps face).factor)
    (bank : Occurrence.SeamBank matching maps positive) :
    (Transport.ofPath bank (LoopTorus.link.closedPath rfl)).map =
      Occurrence.SeamPath.crossingsMatrix bank
        [(⟨0, by decide⟩, false), (⟨1, by decide⟩, true), (⟨2, by decide⟩, false),
         (⟨0, by decide⟩, true), (⟨1, by decide⟩, false), (⟨2, by decide⟩, true)] := by
  let path := LoopTorus.link.closedPath rfl
  have entries := path.crossings_eq_of_source_slots
    ([(⟨0, by decide⟩, false), (⟨1, by decide⟩, true), (⟨2, by decide⟩, false),
      (⟨0, by decide⟩, true), (⟨1, by decide⟩, false), (⟨2, by decide⟩, true)] :
      List (Fin LoopTorus.owner.internalEdges.length × Bool)) (by
        rewrite [LoopTorus.link.closedPath_sources rfl]
        rfl)
  exact (Transport.ofPath bank path).map_eq.trans
    ((Occurrence.SeamPath.matrix_crossings bank path).trans
      (congrArg (Occurrence.SeamPath.crossingsMatrix bank) entries))

/-- The actual original matching supplies the shared frame transitions and inverse caches. -/
private def originalBank := Occurrence.SeamBank.ofMatching LoopTorusMetric.originalMatching
  (fun face => LoopTorusMetric.originalMaps.get face) LoopTorusMetric.originalMaps_positive

/-- The original closed path transports with the actual loop-torus transition bank. -/
private def originalTransport :=
  Transport.ofPath originalBank (LoopTorus.link.closedPath rfl)

/-- The actual product retains the original six signed crossings in their original order. -/
private theorem actual_product : originalTransport.map =
    Occurrence.SeamPath.crossingsMatrix originalBank
      [(⟨0, by decide⟩, false), (⟨1, by decide⟩, true), (⟨2, by decide⟩, false),
       (⟨0, by decide⟩, true), (⟨1, by decide⟩, false), (⟨2, by decide⟩, true)] :=
  original_product _ _ _ _ _ originalBank

/-- Every selected crossing reads its actual original face parameter maps. -/
private theorem actual_crossing_parameter (cell : Fin LoopTorus.owner.internalEdges.length) (reversed : Bool) :
    (originalBank.isometry cell reversed).parameterMap =
      (LoopTorusMetric.originalMaps.get (LoopTorus.incidence.corner (.interior cell reversed)).face).compose
        (LoopTorusMetric.originalMaps.get (LoopTorus.incidence.corner (.interior cell (!reversed))).face).inverse :=
  originalBank.parameterMap_eq cell reversed

/-- Both original face maps retain their unit parameter factors. -/
private theorem actual_map_factor (face : Fin 2) :
    (LoopTorusMetric.originalMaps.get face).factor = 1 := by
  unfold LoopTorusMetric.originalMaps
  rewrite [DependentVector.ofFn_get]
  rfl

/-- Every original crossing transports the common parameter with unit factor. -/
private theorem actual_crossing_factor (cell : Fin LoopTorus.owner.internalEdges.length) (reversed : Bool) :
    (originalBank.isometry cell reversed).parameterMap.factor = 1 := by
  have readback := congrArg Pair.ParameterMap.factor (actual_crossing_parameter cell reversed)
  change (originalBank.isometry cell reversed).parameterMap.factor =
    (LoopTorusMetric.originalMaps.get (LoopTorus.incidence.corner (.interior cell (!reversed))).face).factor⁻¹ *
      (LoopTorusMetric.originalMaps.get (LoopTorus.incidence.corner (.interior cell reversed)).face).factor at readback
  rewrite [readback, actual_map_factor, actual_map_factor]
  decide

/-- The product's parameter map uses the original closed path's endpoint maps. -/
private theorem actual_endpoint_parameter : originalTransport.isometry.parameterMap =
    (LoopTorusMetric.originalMaps.get LoopTorus.link.first.face).compose
      (LoopTorusMetric.originalMaps.get LoopTorus.link.first.face).inverse :=
  originalTransport.parameterMap_eq

end LoopTorusSeamTransport

namespace OccurrenceFilling

open TestPurelib.Topology.Surface
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (transform transform_nonzero)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Data.Rat.Fraction (Rational)

/-- The original closed occurrence path. -/
private def path := LoopTorus.link.closedPath rfl
/-- The original matching bank. -/
private def bank := Occurrence.SeamBank.ofMatching LoopTorusMetric.originalMatching
  (fun face => LoopTorusMetric.originalMaps.get face) LoopTorusMetric.originalMaps_positive
/-- The original path transport. -/
private def transport := Transport.ofPath bank path
/-- The original nonzero outgoing edge. -/
private def vector : Point Rational :=
  (LoopTorusMetric.originalMatching.bank.get LoopTorus.link.first.face).triangle.edgeVectorAt
    LoopTorus.link.first.position
/-- The retained original edge is nonzero. -/
private theorem vector_nonzero : vector ≠ ⟨0, 0⟩ :=
  (LoopTorusMetric.originalMatching.bank.get LoopTorus.link.first.face).triangle.edgeVectorAt_nonzero
    LoopTorus.link.first.position
/-- The actual inverse original star word and its retained scans. -/
private def filling := Occurrence.Filling.ofInverse (positive := by decide) LoopTorus.link rfl transport
  vector vector_nonzero

/-- The constructed filling retains the original signed vertex. -/
private theorem occurrences : filling.occurrences = [(⟨0, by decide⟩, false)] := rfl

/-- The retained scanner reads the original link contribution. -/
private theorem turn : filling.turn =
    Occurrence.vertexContribution LoopTorusMetric.originalMatching.bank LoopTorus.order (by decide)
      LoopTorusMetric.originalMaps LoopTorusMetric.originalMaps_positive := by
  exact Occurrence.Filling.star_turn LoopTorus.link rfl _

/-- The actual reversed star word acts by the constructed filling's scanned turn. -/
private theorem ray :
    let word := (Occurrence.Word.ofPath path).reverse
    Occurrence.ray LoopTorusMetric.originalMatching.bank LoopTorusMetric.originalMaps LoopTorus.link.first
        (transform (Occurrence.Word.matrix bank word).matrix vector)
        (transform_nonzero (Occurrence.Word.matrix bank word) vector vector_nonzero) =
      Direction.multiply (by decide) filling.turn.direction
        (Occurrence.ray LoopTorusMetric.originalMatching.bank LoopTorusMetric.originalMaps
          LoopTorus.link.first vector vector_nonzero) :=
  Occurrence.Filling.ofInverse_ray (positive := by decide) LoopTorus.link rfl transport vector vector_nonzero

/-- The same actual filled boundary has its enclosed coefficient at every paired cell. -/
private theorem coefficient (index : Fin LoopTorus.owner.internalEdges.length) :
    (Occurrence.Word.ofPath path).reverse.coefficient index = filling.enclosedCoefficient index :=
  filling.boundary_coefficient index

/-- The actual closed original word, with all six signed crossings. -/
private def word := Occurrence.Word.ofPath path
/-- Whisker the original star and its reversed filling by that actual word. -/
private def composite := Occurrence.Filling.whisker word
  (Occurrence.Filling.append filling (Occurrence.Filling.reverse filling))

/-- Both signs of the original vertex remain in their original filling order. -/
private theorem composite_occurrences : composite.occurrences =
    [(⟨0, by decide⟩, false), (⟨0, by decide⟩, true)] := rfl

/-- The complete composite word acts on the original nonzero vector by the computed turn. -/
private theorem composite_ray :
    let boundary := word.append ((word.reverse.append word.reverse.reverse).append word.reverse)
    Occurrence.ray LoopTorusMetric.originalMatching.bank LoopTorusMetric.originalMaps LoopTorus.link.first
        (transform (Occurrence.Word.matrix bank boundary).matrix vector)
        (transform_nonzero (Occurrence.Word.matrix bank boundary) vector vector_nonzero) =
      Direction.multiply (by decide) composite.turn.direction
        (Occurrence.ray LoopTorusMetric.originalMatching.bank LoopTorusMetric.originalMaps
          LoopTorus.link.first vector vector_nonzero) :=
  composite.ray_action LoopTorus.link.first rfl vector vector_nonzero

/-- The complete composite uses the signed sum of its original retained link readings. -/
private theorem composite_turn : composite.turn =
    Lifted.sum (by decide)
      (Occurrence.Filling.starReadingTurn (matching := LoopTorusMetric.originalMatching) (positive := by decide)
        (maps := LoopTorusMetric.originalMaps) (factorPositive := LoopTorusMetric.originalMaps_positive))
      composite.starReadings := composite.turn_eq

/-- Cancel the original six-crossing retrace by its actual finite word homotopy. -/
private def cancelled := Occurrence.Filling.boundary
  (Occurrence.Filling.retrace (positive := by decide) (bank := bank) word)
  (.cancel word)

/-- The cancellation preserves the ray action for the constructed empty boundary. -/
private theorem cancelled_ray : cancelled.RayAction := cancelled.ray_action

end OccurrenceFilling

namespace OccurrenceGlobalFace

open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Surfaces.Triangulation.Turning
open Purelib.Topology.Surface.Triangulation
open Purelib.Data.Vector.Basic (vectorOfFn)
open TestPurelib.Topology.Surface
open TestPurelib.Geometry.LoopTorusMetric

/-- The single original vertex retains its actual cyclic link order. -/
private def orders := vectorOfFn fun _ : Fin 1 => LoopTorus.order

/-- The original first face uses its own retained sector derivation. -/
private def firstFace :
    Balance bank (Expression.corners (Corner.faceEnumeration LoopTorus.owner 0)) (.half 1) :=
  Balance.face_corners 0

/-- The original second face uses its own retained sector derivation. -/
private def secondFace :
    Balance bank (Expression.corners (Corner.faceEnumeration LoopTorus.owner 1)) (.half 1) :=
  Balance.face_corners 1

/-- The retained original face-major corner enumeration balances without a manifold. -/
private def originalFaces :
    Balance bank (Expression.corners (Corner.enumeration LoopTorus.owner)) (.half 2) :=
  Balance.face_order_half_sum

/-- The actual six-corner link is normalized using its original vertex order. -/
private def originalVertex :
    Balance bank (Expression.totalContribution (realization := bank) (orders := orders))
      (.add (.half (2 * (((List.ofFn fun vertex : Fin 1 => vertex).filter
        fun vertex => (orders vertex).closed).length : Int) +
        (((List.ofFn fun vertex : Fin 1 => vertex).filter
          fun vertex => !(orders vertex).closed).length : Int)))
        (.negate (Expression.corners ((List.ofFn fun vertex : Fin 1 => vertex).flatMap
          fun vertex => (orders vertex).corners)))) :=
  Balance.vertex_sum_normalize

/-- Both original face parameters are those of the supplied metric bank. -/
private theorem original_determinants :
    (inputs 0).form.determinant = 1 ∧ (inputs 1).form.determinant = 1 :=
  ⟨original_parameter 0, original_parameter 1⟩

end OccurrenceGlobalFace

namespace OccurrenceOriginalExpression

open TestPurelib.Topology.Surface
open TestPurelib.Geometry
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Surfaces.Triangulation.Turning
open Purelib.Topology.Surface.Triangulation (LinkOrder)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)

/-- The original vertex keeps its supplied checked occurrence link. -/
private def orders : VectorData (LinkOrder LoopTorus.owner) 1 := vectorOfFn fun _ => LoopTorus.order

/-- The expression is indexed by the bank of the actual original occurrence matching. -/
private def contribution : Expression LoopTorusMetric.originalMatching.bank :=
  Expression.vertexContribution (orders := orders) 0

/-- Readback retains all six ordered corner occurrences of the original repeated vertex. -/
private theorem contribution_readback : contribution =
    .add (.half 2) (.negate (Expression.corners [
      ⟨0, 0⟩, ⟨1, 2⟩, ⟨0, 2⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩])) := by
  unfold contribution Expression.vertexContribution orders
  rewrite [vectorOfFn_apply]
  rfl

/-- The expression's bank is the same original retained matching bank. -/
private theorem original_bank : LoopTorusMetric.originalMatching.bank = LoopTorusMetric.bank := rfl

/-- The supplied order is certified for the actual original incidence. -/
private theorem original_link : LoopTorus.incidence.VertexLink 0 (orders 0) := by
  unfold orders
  rewrite [vectorOfFn_apply]
  exact LoopTorus.link

end OccurrenceOriginalExpression

namespace OccurrenceWordHomotopy

open TestPurelib.Topology.Surface
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

/-- The original six-crossing link, retaining its occurrence indices. -/
private def word := Occurrence.Word.ofPath (LoopTorus.link.closedPath rfl)

/-- The supplied original seam bank and its inverse caches. -/
private def bank := Occurrence.SeamBank.ofMatching LoopTorusMetric.originalMatching
  (fun face => LoopTorusMetric.originalMaps.get face) LoopTorusMetric.originalMaps_positive

/-- The original ordered signed crossings remain distinct occurrences. -/
private theorem crossings : word.crossings =
    [(⟨0, by decide⟩, false), (⟨1, by decide⟩, true), (⟨2, by decide⟩, false),
     (⟨0, by decide⟩, true), (⟨1, by decide⟩, false), (⟨2, by decide⟩, true)] := by
  let path := LoopTorus.link.closedPath rfl
  exact (Occurrence.Word.ofPath_crossings path).trans (path.crossings_eq_of_source_slots _ (by
    rewrite [LoopTorus.link.closedPath_sources rfl]
    rfl))

/-- The actual route followed by its reversal is related to the empty original word. -/
private def retrace : Occurrence.Word.Homotopy (word.append word.reverse) (.nil _) := .cancel word

/-- The relation itself yields invariance for the same original bank. -/
private theorem retrace_product : Occurrence.Word.matrix bank (word.append word.reverse) =
    Matrix2.Invertible.identity (by decide) := retrace.matrix_eq bank

/-- Every original signed cell coefficient is preserved by the actual retrace. -/
private theorem retrace_coefficient (cell : Fin LoopTorus.owner.internalEdges.length) :
    (word.append word.reverse).coefficient cell = 0 := retrace.coefficient_eq cell

end OccurrenceWordHomotopy

end TestPurelib.Geometry.LoopTorus.Occurrence
