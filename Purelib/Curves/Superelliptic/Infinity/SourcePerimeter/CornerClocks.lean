module

public import Purelib.Curves.Superelliptic.Infinity.Boundary.Grid
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Ramification
public import Purelib.Geometry.Rational.Affine.Segment.Ray
public import Purelib.Geometry.Rational.Box.Square.Corners
import Purelib.Data.Vector.Dependent
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Charts.Branch
import Purelib.Curves.Superelliptic.Branches.Mesh.Sewing
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Conjugate.Arithmetic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Power
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Curves.Superelliptic.Branches.Grid
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Partition
import Purelib.Data.List.Flatten
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Subdivision
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
import Purelib.Polynomial.Geometry.Grid.CellBoundary.Sides
import Purelib.Tactic.Ring

/-!
# Exact corner clocks on the original signed source perimeter

The primitive infinity base power pulls a positive parameter ray through an
ordered square corner back to a positive ordinary-base ray. Each signed
source occurrence has one row of four exact affine intersection checks.
The row keeps all corner slots, including coincident pulled-back rays.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Scale (scale)
open Purelib.Data.Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Affine.Segment
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

/-- The ordinary-base direction of the positive parameter ray at the original corner slot. -/
@[expose] def cornerBaseDirection (curve : Curve sheets) (corner : Fin 4) : Canonical :=
  ((Box.Square.corner 1 corner) ^ curve.infinityBasePower)⁻¹

/-- A unit square corner has at least one nonzero rational coordinate. -/
private theorem unitCorner_nonzero (corner : Fin 4) : Box.Square.corner 1 corner ≠ 0 := by
  unfold Box.Square.corner
  split
  · decide
  · split
    · decide
    · split <;> decide

/-- A unit corner's primitive Gaussian power is nonzero. -/
private theorem cornerPower_nonzero (curve : Curve sheets) (corner : Fin 4) :
    (Box.Square.corner 1 corner) ^ curve.infinityBasePower ≠ 0 :=
  Gaussian.Power.pow_ne_zero_direct _ (unitCorner_nonzero corner) _

/-- The ordinary-base direction used in the exact intersection condition is nonzero. -/
theorem cornerBaseDirection_ne_zero (curve : Curve sheets) (corner : Fin 4) :
    cornerBaseDirection curve corner ≠ 0 :=
  Gaussian.Field.inv_ne_zero_direct (cornerPower_nonzero curve corner)

/-- The determinant of an original horizontal edge uses its signed height and transverse difference. -/
private theorem horizontal_origin_determinant {first last : Canonical}
    (same : last.im = first.im) :
    Affine.Triangle.determinant 0 first last = (first.re - last.re) * first.im := by
  simp only [-eq_self, -iff_self, Affine.Triangle.determinant, Gaussian.Basic.zero_re, Gaussian.Basic.zero_im]
  rw [same]
  ring1

/-- The determinant of an original vertical edge uses its signed abscissa and transverse difference. -/
private theorem vertical_origin_determinant {first last : Canonical}
    (same : last.re = first.re) :
    Affine.Triangle.determinant 0 first last = first.re * (last.im - first.im) := by
  simp only [-eq_self, -iff_self, Affine.Triangle.determinant, Gaussian.Basic.zero_re, Gaussian.Basic.zero_im]
  rw [same]
  ring1

/-- The original signed source key has strictly positive determinant at the origin.

The stored key belongs to its actual retained coarse rectangle side.
The symmetric frame fixes the common coordinate at its signed radius.
Proper dyadic membership fixes the transverse order, including the
reversed top and left words.
-/
theorem sourceKey_origin_determinant_pos
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (source : Fin saved.sources.positions.length) :
    0 < Affine.Triangle.determinant 0 (saved.occurrences.get source).key.1
      (saved.occurrences.get source).key.2 := by
  let key := (saved.occurrences.get source).key
  let bank := saved.framed.bank
  have included : key ∈ saved.sources.keys := saved.occurrences.key_mem source
  have native := Eq.mp (congrArg (fun keys => key ∈ keys) saved.sources.keys_eq) included
  rcases Data.List.Flatten.mem_flatMap.mp native with ⟨⟨cell, side⟩, entryMember, keyMember⟩
  have exterior := ((saved.sources.mem_entries (cell, side)).mp entryMember).2
  have frame := side.edges_on_frame _ cell.box_proper keyMember exterior
  have positive := bank.radius_positive
  cases side with
  | bottom =>
      have geometry := PreparedBoxBoundary.horizontalEdges_geometry _ _ _ _ cell.box_proper.1 keyMember
      have axis : key.1.im = -bank.radius := frame.1.trans (congrArg Box.yLower bank.ambient_eq)
      have read := horizontal_origin_determinant (frame.2.trans frame.1.symm)
      have margin : Affine.Triangle.determinant 0 key.1 key.2 = (key.2.re - key.1.re) * bank.radius := by
        rw [read, axis]
        ring1
      exact (Arithmetic.mul_pos_direct
        (Arithmetic.sub_pos_direct geometry.1) positive).trans_eq margin.symm
  | right =>
      have geometry := PreparedBoxBoundary.verticalEdges_geometry _ _ _ _ cell.box_proper.2 keyMember
      have axis : key.1.re = bank.radius := frame.1.trans (congrArg Box.xUpper bank.ambient_eq)
      have read := vertical_origin_determinant (frame.2.trans frame.1.symm)
      rw [axis] at read
      exact (Arithmetic.mul_pos_direct positive
        (Arithmetic.sub_pos_direct geometry.1)).trans_eq read.symm
  | top =>
      have original := (PreparedBoxBoundary.mem_reverseEdges _ key.swap).mp keyMember
      have geometry := PreparedBoxBoundary.horizontalEdges_geometry _ _ _ _ cell.box_proper.1 original
      have axis : key.1.im = bank.radius := frame.1.trans (congrArg Box.yUpper bank.ambient_eq)
      have read := horizontal_origin_determinant (frame.2.trans frame.1.symm)
      rw [axis] at read
      exact (Arithmetic.mul_pos_direct
        (Arithmetic.sub_pos_direct geometry.1) positive).trans_eq read.symm
  | left =>
      have original := (PreparedBoxBoundary.mem_reverseEdges _ key.swap).mp keyMember
      have geometry := PreparedBoxBoundary.verticalEdges_geometry _ _ _ _ cell.box_proper.2 original
      have axis : key.1.re = -bank.radius := frame.1.trans (congrArg Box.xLower bank.ambient_eq)
      have read := vertical_origin_determinant (frame.2.trans frame.1.symm)
      have margin : Affine.Triangle.determinant 0 key.1 key.2 = bank.radius * (key.1.im - key.2.im) := by
        rw [read, axis]
        ring1
      exact (Arithmetic.mul_pos_direct positive
        (Arithmetic.sub_pos_direct geometry.1)).trans_eq margin.symm

/-- Two clocks of the original signed occurrence scale its origin determinant by their exact width.

The original signed endpoint pair supplies the coefficient. The identity
also applies to equal clocks and to clocks in reversed order.
-/
theorem sourcePoint_origin_determinant
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (source : Fin saved.sources.positions.length) (first last : Rational) :
    let occurrence := saved.occurrences.get source
    Affine.Triangle.determinant 0 (occurrence.point first) (occurrence.point last) =
      (last - first) * Affine.Triangle.determinant 0 occurrence.key.1 occurrence.key.2 := by
  let occurrence := saved.occurrences.get source
  change Affine.Triangle.determinant 0 (occurrence.point first) (occurrence.point last) = _
  rw [occurrence.point_eq first, occurrence.point_eq last]
  simp only [-eq_self, -iff_self, Affine.Triangle.determinant, Affine.line, Gaussian.Basic.zero_re,
    Gaussian.Basic.zero_im, Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
    Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im]
  ring1

/-- A strict forward clock interval of the original signed source gives a positive origin determinant. -/
theorem sourcePoint_origin_determinant_pos
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (source : Fin saved.sources.positions.length) {first last : Rational} (ordered : first < last) :
    let occurrence := saved.occurrences.get source
    0 < Affine.Triangle.determinant 0 (occurrence.point first) (occurrence.point last) :=
  (Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct ordered)
    (sourceKey_origin_determinant_pos saved source)).trans_eq
    (sourcePoint_origin_determinant saved source first last).symm

/-- No nonzero direction through the origin is collinear with an actual signed source edge.

The original stored key and its signed endpoints are used directly. Its
nonzero origin determinant excludes the all-clock zero outcome of the
general ray comparison.
-/
theorem source_not_collinear
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (source : Fin saved.sources.positions.length) {direction : Canonical} (nonzero : direction ≠ 0) :
    let key := (saved.occurrences.get source).key
    ¬ ∀ clock : Rational,
      Affine.Triangle.determinant 0 direction (Affine.line key.1 (key.2 - key.1) clock) = 0 :=
  Ray.not_collinear_of_endpoint_determinant_ne_zero nonzero
    (sourceKey_origin_determinant_pos saved source).ne'

/-- Materialize the exact ray clocks on one original signed occurrence in square corner order.

The two endpoints retain that occurrence's original orientation. The four
outcomes use the corresponding primitive base directions independently,
including when different slots give an equal direction or clock.
-/
def cornerClocks (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (source : Fin saved.sources.positions.length) :
    DependentVector (fun corner : Fin 4 =>
      Ray.Crossing (saved.occurrences.get source).key.1 (saved.occurrences.get source).key.2
        (cornerBaseDirection curve corner)) :=
  let original := saved.occurrences.get source
  let key := original.key
  DependentVector.ofFn fun corner => Ray.crossing key.1 key.2 (cornerBaseDirection curve corner)

/-- Read the actual exact affine intersection retained at a native corner slot. -/
theorem cornerClocks_get (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (source : Fin saved.sources.positions.length) (corner : Fin 4) :
    (cornerClocks saved source).get corner =
      Ray.crossing (saved.occurrences.get source).key.1 (saved.occurrences.get source).key.2
        (cornerBaseDirection curve corner) :=
  let key := (saved.occurrences.get source).key
  DependentVector.ofFn_get
    (fun slot : Fin 4 => Ray.crossing key.1 key.2 (cornerBaseDirection curve slot)) corner

/-- A successful exact ray check supplies a subdivision endpoint at that same rational clock. -/
def cornerClockEndpoint
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (source : Fin saved.sources.positions.length) (corner : Fin 4) {clock : Rational}
    (hit : Ray.Hit (saved.occurrences.get source).key.1 (saved.occurrences.get source).key.2
      (cornerBaseDirection curve corner) clock) : Subdivision.Endpoint :=
  ⟨clock, hit.unit⟩

/-- The exact corner subdivision endpoint keeps the candidate's unchanged rational parameter. -/
theorem cornerClockEndpoint_parameter
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (source : Fin saved.sources.positions.length) (corner : Fin 4) {clock : Rational}
    (hit : Ray.Hit (saved.occurrences.get source).key.1 (saved.occurrences.get source).key.2
      (cornerBaseDirection curve corner) clock) :
    (cornerClockEndpoint saved source corner hit).parameter = clock := (rfl)

/-- An actual positive ray contact on the original signed occurrence passes the exact candidate check. -/
theorem cornerClock_hit_of_point_eq
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (source : Fin saved.sources.positions.length) (corner : Fin 4) {clock scalar : Rational}
    (unit : 0 ≤ clock ∧ clock ≤ 1) (positive : 0 < scalar)
    (same : (saved.occurrences.get source).point clock = scale scalar (cornerBaseDirection curve corner)) :
    Ray.Hit (saved.occurrences.get source).key.1 (saved.occurrences.get source).key.2
      (cornerBaseDirection curve corner) clock :=
  Ray.Hit.of_scale (cornerBaseDirection_ne_zero curve corner) unit positive
    (((saved.occurrences.get source).point_eq clock).symm.trans same)

/-- A certified candidate retains the original signed point and its exact positive ordinary-base scale.

Its reciprocal is the same corner's primitive power scaled by the inverse
of that factor. The equation gives the base value for the original
primitive-root comparison at the displayed clock.
-/
theorem cornerClock_point_and_reciprocal_eq
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (source : Fin saved.sources.positions.length) (corner : Fin 4) {clock : Rational}
    (hit : Ray.Hit (saved.occurrences.get source).key.1 (saved.occurrences.get source).key.2
      (cornerBaseDirection curve corner) clock) :
    let point := (saved.occurrences.get source).point clock
    let factor := Ray.factor (cornerBaseDirection curve corner) point
    0 < factor ∧ point = scale factor (cornerBaseDirection curve corner) ∧
      point⁻¹ = scale factor⁻¹ ((Box.Square.corner 1 corner) ^ curve.infinityBasePower) := by
  let original := saved.occurrences.get source
  let direction := cornerBaseDirection curve corner
  let point := original.point clock
  let factor := Ray.factor direction point
  have affine := original.point_eq clock
  have factorEq := congrArg (Ray.factor direction) affine
  obtain ⟨positiveAffine, rayAffine⟩ := hit.read
  have positive : 0 < factor :=
    Eq.mpr (congrArg (fun value : Rational => (0 : Rational) < value) factorEq) positiveAffine
  have ray : point = scale factor direction :=
    affine.trans (rayAffine.trans (congrArg (fun value => scale value direction) factorEq.symm))
  refine ⟨positive, ray, ?_⟩
  calc
    point⁻¹ = (scale factor direction)⁻¹ := congrArg (fun value : Canonical => value⁻¹) ray
    _ = scale factor⁻¹ direction⁻¹ :=
      Gaussian.Scale.inv_scale factor direction positive.ne' (cornerBaseDirection_ne_zero curve corner)
    _ = scale factor⁻¹ ((Box.Square.corner 1 corner) ^ curve.infinityBasePower) :=
      congrArg (scale factor⁻¹) (Gaussian.Basic.Canonical.inv_inv_nonzero _ (cornerPower_nonzero curve corner))

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
