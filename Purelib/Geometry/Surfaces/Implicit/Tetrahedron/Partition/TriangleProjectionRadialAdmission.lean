module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.Boundary
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.TriangleProjectionRadialExistence
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.TriangleProjectionRadialUniqueness
import Purelib.Data.Fin.Check
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Checked radial admission of an original sampled volume -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume.RadialCenter

open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (CheckedFaces Index Location)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {box other : Box} {partition : box.Partition} {otherPartition : other.Partition}
  {equation otherEquation : Sparse Rational 3} {volume : SectionVolume equation partition}
  {next : SectionVolume otherEquation otherPartition} {center : Vector3 Rational}

set_option genInjectivity false in
/-- One original sampled volume with a strict common centre and unique positive ray zeros.

The retained data keeps the original centre location and reading, the
checked face matches, and the finite sign evidence for outer vertices
and zero-containing tetrahedra. Every nonstationary rational ray has an
exact sampled zero at a positive clock.
-/
public structure Admission (volume : SectionVolume equation partition) (center : Vector3 Rational) where
  /-- The original box is proper. -/
  proper : box.Proper
  /-- The original tetrahedron pairs agree at all shared points. -/
  faces : CheckedFaces partition
  /-- The exact original sampled interior centre. -/
  start : CenterReading volume center
  /-- Its retained sampled affine reading is strictly negative. -/
  negative : start.value < 0
  /-- Every original vertex lying on the outer boundary has positive sampled value. -/
  boundaryVertices : ∀ occurrence, volume.BoundaryVertexPositive occurrence
  /-- Every original tetrahedron passes the exact centre admissibility test. -/
  cells : ∀ cell, Cell volume center cell

namespace Admission

set_option genInjectivity false in
/-- A sampled volume's checked radial admission or the precise first failed original test. -/
public inductive Inspection (volume : SectionVolume equation partition) (center : Vector3 Rational) where
  /-- The indicated coordinate of the proposed centre is outside its strict open interval. -/
  | exterior (axis : Fin 3) (failed : ¬ ((box.axis axis).lower < spatialCoordinate center axis ∧
      spatialCoordinate center axis < (box.axis axis).upper))
  /-- The actual sampled centre reading is nonnegative. -/
  | centerNonnegative (start : CenterReading volume center) (nonnegative : 0 ≤ start.value)
  /-- The indicated original boundary vertex occurrence fails the strict sampled sign test. -/
  | boundary (site : BoundaryVertexIndex partition) (failed : ¬ volume.BoundaryVertexPositive site)
  /-- The indicated original zero-containing cell fails the strict centre extension test. -/
  | cell (cell : Index partition) (failed : ¬ Cell volume center cell)
  /-- The same original volume retains the checked centre and finite original sign evidence. -/
  | admitted (saved : Admission volume center)

/-- Check a common centre against the original box, sampled values, and original tetrahedral partition. -/
public def inspect (volume : SectionVolume equation partition) (proper : box.Proper)
    (faces : CheckedFaces partition) (center : Vector3 Rational) : Inspection volume center :=
  match Check.check (fun axis => (box.axis axis).lower < spatialCoordinate center axis ∧
      spatialCoordinate center axis < (box.axis axis).upper) with
  | .invalid axis failed => .exterior axis failed
  | .valid interior =>
    let start := CenterReading.read volume proper interior
    if negative : start.value < 0 then
      match volume.inspectPositiveBoundary with
      | .invalid site failed => .boundary site failed
      | .valid signed =>
        match RadialCenter.inspect volume center with
        | .invalid cell failed => .cell cell failed
        | .valid cells => .admitted ⟨proper, faces, start, negative, signed, cells⟩
    else .centerNonnegative start (Arithmetic.le_of_not_gt_direct negative)

/-- The finite original vertex certificate gives strict positive value on every actual outer face. -/
public theorem boundary (saved : Admission volume center) : volume.PositiveBoundary :=
  positiveBoundary_of_vertices saved.boundaryVertices

/-- The finite original cell certificate pays the actual positive ray uniqueness premise. -/
public theorem unique (saved : Admission volume center) : Admitted volume center := admitted saved.cells

set_option genInjectivity false in
/-- A forward root of one admitted volume, retaining its exact original centre and boundary readbacks. -/
public structure RayHit (saved : Admission volume center) (direction : Fin 3 → Rational) where
  /-- The actual original ray exit and both endpoint locations and readings. -/
  endpoints : RayEndpoints volume center direction
  /-- The ray search reuses the admitted centre's original location. -/
  centerLocation_eq : endpoints.centerLocation = saved.start.location
  /-- The ray search uses the exact retained original sampled centre value. -/
  centerValue_eq : endpoints.centerValue = saved.start.value
  /-- The exact original sampled ray root, obtained by the existing segment solver. -/
  root : RayRoot endpoints saved.proper

/-- Search a nonstationary original ray using the retained exact centre and the finite admitted signs. -/
public def find (saved : Admission volume center) (direction : Fin 3 → Rational)
    (nonzero : ¬ ∀ axis, direction axis = 0) : RayHit saved direction := by
  have read := inspectRayFrom_reads saved.start saved.proper saved.faces direction
  match outcome : inspectRayFrom saved.start saved.proper saved.faces direction with
  | .stationary zero => exact False.elim (nonzero zero)
  | .centerNonnegative endpoints nonnegative =>
    rw [outcome] at read
    exact False.elim (saved.negative.2 (read.2 ▸ nonnegative))
  | .exitNonpositive endpoints _ nonpositive =>
    have sign := saved.boundary.atFace endpoints.exit.axis endpoints.exit.upper endpoints.exitLocation
      endpoints.exit.onFace
    exact False.elim (sign.2 (endpoints.exitValue_eq ▸ nonpositive))
  | .found endpoints root =>
    rw [outcome] at read
    exact ⟨endpoints, read.1, read.2, root⟩

namespace RayHit

/-- The actual spatial coordinates of the retained positive ray zero. -/
@[expose] public def point {direction : Fin 3 → Rational} {saved : Admission volume center}
    (hit : RayHit saved direction) : Fin 3 → Rational :=
  pointOnLine (spatialCoordinate center) direction hit.root.clock

end RayHit

/-- A checked original zero of an admitted volume is different from its negative centre. -/
public theorem direction_nonzero (saved : Admission volume center) {point : Fin 3 → Rational}
    (place : Location partition point) (zero : volume.affineValue place = 0) :
    ¬ ∀ axis, radialDirection center point axis = 0 := by
  intro flat
  have agrees (axis : Fin 3) : point axis = spatialCoordinate center axis := by
    calc
      _ = radialDirection center point axis + spatialCoordinate center axis := by unfold radialDirection; ring1
      _ = _ := by rw [flat axis, zero_add]
  let same := place.ofEqualCoordinates agrees
  have read := volume.affineValue_agrees saved.faces saved.proper saved.start.location same
  exact saved.negative.ne (saved.start.value_eq.trans (read.trans zero))

/-- Project an actual sampled zero to the unique positive zero of another independently admitted volume. -/
public def project (source : Admission volume center) (target : Admission next center)
    {point : Fin 3 → Rational} (placed : Location partition point) (zero : volume.affineValue placed = 0) :
    RayHit target (radialDirection center point) :=
  target.find (radialDirection center point) (source.direction_nonzero placed zero)

namespace RayHit

/-- Project back from the retained exact target zero, preserving both original location owners. -/
public def reverse {point : Fin 3 → Rational} {target : Admission next center}
    (there : RayHit target (radialDirection center point)) (source : Admission volume center) :
    RayHit source (radialDirection center there.point) :=
  target.project source there.root.location there.root.zero

end RayHit

/-- Clock one on the centre-to-point ray reads the original source point. -/
private theorem unitRay (center : Vector3 Rational) (point : Fin 3 → Rational) (axis : Fin 3) :
    point axis = pointOnLine (spatialCoordinate center) (radialDirection center point) 1 axis := by
  unfold pointOnLine radialDirection
  ring1

/-- The backward ray uses the original ray with the product of the two exact positive clocks. -/
private theorem productRay {source : Admission volume center} {target : Admission next center}
    {point : Fin 3 → Rational} (there : RayHit target (radialDirection center point))
    (back : RayHit source (radialDirection center there.point)) (axis : Fin 3) :
    back.point axis = pointOnLine (spatialCoordinate center) (radialDirection center point)
      (back.root.clock * there.root.clock) axis := by
  let origin := spatialCoordinate center axis
  let direction := radialDirection center point axis
  have scaled : radialDirection center there.point axis = there.root.clock * direction := by
    change origin + there.root.clock * direction - origin = there.root.clock * direction
    ring1
  change origin + back.root.clock * radialDirection center there.point axis =
    origin + (back.root.clock * there.root.clock) * direction
  rw [scaled, mul_assoc]

/-- The exact positive forward and reverse clocks are reciprocal.

The original source zero is on its ray at clock one. The returned zero
uses the product clock on that same ray. Uniqueness compares their two
actual original locations, including different tetrahedral seam owners.
-/
public theorem return_clock_mul (source : Admission volume center) {target : Admission next center}
    {point : Fin 3 → Rational} (placed : Location partition point) (zero : volume.affineValue placed = 0)
    (there : RayHit target (radialDirection center point))
    (back : RayHit source (radialDirection center there.point)) : back.root.clock * there.root.clock = 1 := by
  let first := placed.ofEqualCoordinates (unitRay center point)
  let last := back.root.location.ofEqualCoordinates (productRay there back)
  have positive := Arithmetic.mul_pos_direct (back.root.positive source.faces) (there.root.positive target.faces)
  exact (RadialCenter.clock_eq source.proper source.faces source.unique (radialDirection center point)
    (by decide +kernel) positive first last zero back.root.zero).symm

/-- The independently projected original zero returns to its exact original spatial coordinates. -/
public theorem return_point_eq (source : Admission volume center) {target : Admission next center}
    {point : Fin 3 → Rational} (placed : Location partition point) (zero : volume.affineValue placed = 0)
    (there : RayHit target (radialDirection center point))
    (back : RayHit source (radialDirection center there.point)) (axis : Fin 3) : back.point axis = point axis :=
  (productRay there back axis).trans ((congrArg
    (fun clock => pointOnLine (spatialCoordinate center) (radialDirection center point) clock axis)
    (source.return_clock_mul placed zero there back)).trans (unitRay center point axis).symm)

end Admission
end Purelib.Geometry.Surfaces.Implicit.SectionVolume.RadialCenter
