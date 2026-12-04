module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrameDirection
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.Tangent
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Geometry.Plane.Point.Affine
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Ports
import Purelib.Tactic.Ring

/-! # Interpolate the actual original tangent-chord word through its calibrated graph metric frame -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Geometry.Rational.Plane.Turn.Path (value)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {depth : Nat}

/-- The literal physical chord between the original rational port tags. -/
@[expose] public def contactChordPoint (piece : ContactPiece cell depth) (clock : Rational) : Canonical :=
  let first := (piece.port false).tag
  let last := (piece.port true).tag
  let point := Point.Affine.affineCombination (1 - clock) (⟨first.re, first.im⟩ : Point Rational)
    clock ⟨last.re, last.im⟩
  ⟨point.x, point.y⟩

/-- Every point of the original rational port chord lies in the same original leaf. -/
private theorem contactChordPoint_inside (piece : ContactPiece cell depth) (clock : Rational)
    (low : 0 ≤ clock) (hi : clock ≤ 1) :
    cell.sample.box.Contains (contactChordPoint piece clock) := by
  let first := (piece.port false).tag
  let last := (piece.port true).tag
  have entry := piece.port_point_inside false (piece.port false).midpoint_inside
  have exit := piece.port_point_inside true (piece.port true).midpoint_inside
  let box := cell.sample.box
  have x := Box.coordinate_between (lower := box.xLower) (upper := box.xUpper) (first := first.re) (last := last.re)
    ⟨entry.1, entry.2.1⟩ ⟨exit.1, exit.2.1⟩ ⟨low, hi⟩
  have y := Box.coordinate_between (lower := box.yLower) (upper := box.yUpper) (first := first.im) (last := last.im)
    entry.2.2 exit.2.2 ⟨low, hi⟩
  have readX : (contactChordPoint piece clock).re = first.re + clock * (last.re - first.re) := by
    dsimp only [contactChordPoint, Point.Affine.affineCombination, first, last]
    ring1
  have readY : (contactChordPoint piece clock).im = first.im + clock * (last.im - first.im) := by
    dsimp only [contactChordPoint, Point.Affine.affineCombination, first, last]
    ring1
  change box.xLower ≤ (contactChordPoint piece clock).re ∧
    (contactChordPoint piece clock).re ≤ box.xUpper ∧
    box.yLower ≤ (contactChordPoint piece clock).im ∧ (contactChordPoint piece clock).im ≤ box.yUpper
  rw [readX, readY]
  exact ⟨x.1, x.2, y.1, y.2⟩

/-- The native tangent on the original retained affine tangent chord. -/
@[expose] public def contactChordTangent (piece : ContactPiece cell depth)
    (clock : Rational) : Point Rational :=
  let ray := value (contactTangentEdge piece) 1 clock
  ⟨ray.re, ray.im⟩

/-- The original paired chords interpolate through the actual graph frame at their original physical base tag. -/
@[expose] public def contactTangentFrameInterpolation (piece : ContactPiece cell depth)
    (height : Sparse Rational 2)
    (grid : Quadrature) (clock time : Rational) : Point Rational :=
  let matrix := graphCalibratedFrame height grid (contactChordPoint piece clock)
  Point.Vector.transform (matrix.identityInterpolation time) (contactChordTangent piece clock)

/-- The zero frame parameter reads the literal original unframed tangent chord. -/
public theorem contactTangentFrameInterpolation_zero (piece : ContactPiece cell depth) (height : Sparse Rational 2)
    (grid : Quadrature) (clock : Rational) :
    let ray := value (contactTangentEdge piece) 1 clock
    contactTangentFrameInterpolation piece height grid clock 0 = (⟨ray.re, ray.im⟩ : Point Rational) := by
  unfold contactTangentFrameInterpolation contactChordTangent
  dsimp only
  rw [Matrix.identityInterpolation_zero, Point.Vector.transform_identity]

/-- Each endpoint has its same original port's frame interpolation at every frame parameter. -/
public theorem contactTangentFrameInterpolation_port (piece : ContactPiece cell depth) (height : Sparse Rational 2)
    (grid : Quadrature) (leaving : Bool) (time : Rational) :
    contactTangentFrameInterpolation piece height grid (if leaving then 1 else 0) time =
      contactFrameInterpolation level height grid (piece.port leaving).tag time := by
  let first := (piece.port false).tag
  let last := (piece.port true).tag
  have startPoint : contactChordPoint piece 0 = first := by
    apply Purelib.Data.Gaussian.Basic.ext <;>
      dsimp only [contactChordPoint, Point.Affine.affineCombination, first] <;> ring1
  have finishPoint : contactChordPoint piece 1 = last := by
    apply Purelib.Data.Gaussian.Basic.ext <;>
      dsimp only [contactChordPoint, Point.Affine.affineCombination, last] <;> ring1
  have startRay : contactChordTangent piece 0 = levelVelocity level ⟨first.re, first.im⟩ := by
    unfold contactChordTangent
    dsimp only
    rw [contactTangentEdge_start, levelVelocity_eq_clipTangent]
  have finishRay : contactChordTangent piece 1 = levelVelocity level ⟨last.re, last.im⟩ := by
    unfold contactChordTangent
    dsimp only
    rw [contactTangentEdge_finish, levelVelocity_eq_clipTangent]
  unfold contactTangentFrameInterpolation contactFrameInterpolation
  cases leaving
  · rw [ite_eq_right Bool.false_ne_true, startPoint, startRay]
  · rw [ite_eq_left (rfl : true = true), finishPoint, finishRay]

attribute [local irreducible] contactTangentEdge in
/-- The original tangent chord retains a positive squared floor throughout the entire frame interpolation. -/
public def contactTangentFrameFloor (piece : ContactPiece cell depth) (height : Sparse Rational 2) :
    {floor : Rational // 0 < floor ∧ ∀ grid : Quadrature, ∀ clock time : Rational,
      0 ≤ clock → clock ≤ 1 → 0 ≤ time → time ≤ 1 →
      let image := contactTangentFrameInterpolation piece height grid clock time
      floor ≤ image.x ^ 2 + image.y ^ 2} := by
  let native := (piece.portDerivativeRange false).lower
  have positive : 0 < native := piece.port_regular false
  let floor := graphCalibratedFrameFloor height cell.sample.box (native ^ 2) (Arithmetic.pow_pos_direct positive 2)
  refine ⟨floor.val, floor.property.1, ?_⟩
  intro grid clock time low hi timeLow timeHi
  let position := contactChordPoint piece clock
  let ray := contactChordTangent piece clock
  let canonical : Canonical := ⟨ray.x, ray.y⟩
  have contained := contactChordPoint_inside piece clock low hi
  have entry := piece.port_point_inside false (piece.port false).midpoint_inside
  have exit := piece.port_point_inside true (piece.port true).midpoint_inside
  have readback := contactTangentEdge_read piece clock
  have signed : native ≤ contactTangentComponent piece canonical := by
    unfold canonical ray contactChordTangent
    dsimp only [value]
    rw [readback.1, readback.2]
    exact contactTangentComponent_interpolate piece _ _ entry exit clock low hi
  have nativePaid : native ^ 2 ≤ ray.x ^ 2 + ray.y ^ 2 :=
    (Arithmetic.pow_le_pow_direct positive.le signed 2).trans (contactTangentComponent_sq_le piece canonical)
  exact floor.property.2 grid position contained ray nativePaid time timeLow timeHi

namespace ContactLoop.Cycle

variable {root : Box} {mesh : Mesh root} {height : Sparse Rational 2} {normal : Fin 3} {ambient : Sparse Rational 3}
variable {source : Canonical → Rational} {original : Observation mesh source} {depth : Nat}
variable {clip : ClipObservation original (ambientTrimPolynomial height normal ambient)}
variable {bank : PieceBank clip depth} {seed : Fin bank.rows.length} {table : List bank.Endpoints}
variable {seen : bank.Discovery seed table} (cycle : Cycle seen)

/-- Each frame parameter preserves the entire original closed port word, with both physical sides kept at each seam. -/
public theorem tangentFramePath (grid : Quadrature) (time : Rational) :
    ∃ origin : Point Rational,
      PathEndpoints (fun arc => contactTangentFrameInterpolation arc.2 height grid 0 time)
        (fun arc => contactTangentFrameInterpolation arc.2 height grid 1 time) cycle.word origin origin := by
  obtain ⟨anchor, keys⟩ := seen.closedWord_path cycle.closed
  obtain ⟨tag, tags⟩ := ContactWord.tagCycle keys
  let model := ambientTrimPolynomial height normal ambient
  let read (point : Canonical) := contactFrameInterpolation model height grid point time
  let Arc := Σ cell : ClipCell model source, ContactPiece cell depth
  let begin (arc : Arc) := contactTangentFrameInterpolation arc.2 height grid 0 time
  let finish (arc : Arc) := contactTangentFrameInterpolation arc.2 height grid 1 time
  have endpoints {word : ContactWord model source depth} {first last : Canonical}
      (path : PathEndpoints (ContactWord.tag false) (ContactWord.tag true) word first last) :
      PathEndpoints begin finish word (read first) (read last) := by
    induction path with
    | nil point => exact .nil _
    | @cons arc tail last previous retained =>
      have entry : begin arc = read (ContactWord.tag false arc) :=
        contactTangentFrameInterpolation_port arc.2 height grid false time
      have exit : finish arc = read (ContactWord.tag true arc) :=
        contactTangentFrameInterpolation_port arc.2 height grid true time
      exact (PathEndpoints.cons (retained.castStart exit.symm)).castStart entry
  exact ⟨read tag, endpoints tags⟩

end ContactLoop.Cycle

end Purelib.Geometry.Surfaces.Implicit.Graph
