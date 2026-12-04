module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Turning.Loop
public import Purelib.Geometry.Rational.Polygon.Vertical.Exterior
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Ports
public import Purelib.Geometry.Triangles.Crossing.Chain

/-! # Rational midpoint chord polygons of original implicit contact cycles -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop.Cycle

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Geometry.Rational.Polygon.Vertical
open Purelib.Geometry.Triangles.Crossing
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

variable {root : Box} {mesh : Mesh root} {height : Sparse Rational 2} {normal : Fin 3} {ambient : Sparse Rational 3}
variable {source : Canonical → Rational} {original : Observation mesh source} {depth : Nat}
variable {clip : ClipObservation original (ambientTrimPolynomial height normal ambient)}
variable {bank : PieceBank clip depth} {seed : Fin bank.rows.length} {table : List bank.Endpoints}
variable {seen : bank.Discovery seed table} (cycle : Cycle seen)

/-- The single directed midpoint polygon of the original contact cycle.

Each vertex is the original entry port's rational bracket midpoint. The
actual retained joins show that the next entry tag is the same as the
current exit tag, including at the closing chord.
-/
public def polygonLoops : List (List (Point Rational)) :=
  [cycle.word.map (fun arc => Chain.point (ContactWord.tag false arc))]

/-- The contact polygon has one displayed component with all original entry midpoints. -/
public theorem polygonLoops_eq : cycle.polygonLoops =
    [cycle.word.map (fun arc => Chain.point (ContactWord.tag false arc))] := (rfl)

/-- Zipping successive vertices along an exact path reads its original directed endpoint pairs. -/
private theorem zip_path {Arc : Type} (entry exit : Arc → Canonical) {word : List Arc}
    {first last : Canonical} (path : PathEndpoints entry exit word first last) :
    List.zip (word.map (fun arc => Chain.point (entry arc)))
        ((word.map (fun arc => Chain.point (entry arc))).tail ++ [Chain.point last]) =
      word.map (fun arc => (Chain.point (entry arc), Chain.point (exit arc))) := by
  induction path with
  | nil _ => rfl
  | @cons arc tail last attached retained =>
    cases tail with
    | nil =>
      change [(Chain.point (entry arc), Chain.point last)] =
        [(Chain.point (entry arc), Chain.point (exit arc))]
      rw [attached.nil_eq]
    | cons next rest =>
      change (Chain.point (entry arc), Chain.point (entry next)) :: _ =
        (Chain.point (entry arc), Chain.point (exit arc)) :: _
      rw [attached.cons_start]
      exact congrArg (List.cons (Chain.point (entry arc), Chain.point (entry next))) retained

/-- Every source edge of the midpoint polygon has the exact ordered entry and exit tags of its original arc. -/
public theorem polygon_endpoints :
    (edges cycle.polygonLoops 0).map (fun edge => (edge.start, edge.finish)) =
      cycle.word.map (fun arc =>
        (Chain.point (ContactWord.tag false arc), Chain.point (ContactWord.tag true arc))) := by
  obtain ⟨anchor, keys⟩ := seen.closedWord_path cycle.closed
  obtain ⟨tag, tags⟩ := ContactWord.tagCycle keys
  rw [polygonLoops, edges_single_endpoints]
  have known := zip_path (ContactWord.tag false) (ContactWord.tag true) tags
  cases shape : cycle.word with
  | nil => rfl
  | cons first tail =>
    have initial := (shape ▸ tags).cons_start
    rw [shape, initial] at known
    exact known

/-- Check the rational midpoint polygon with the original exact affine polygon region checker.

The outcome retains the directed polygon and any failed original
component, separation, incidence or exterior check. A successful region
certifies its own chords and finite triangulation.
-/
public def preparePolygon : Region.Preparation cycle.polygonLoops :=
  Region.prepare cycle.polygonLoops

end Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop.Cycle
