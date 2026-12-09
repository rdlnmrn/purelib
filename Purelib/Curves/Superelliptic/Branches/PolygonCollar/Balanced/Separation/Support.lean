module

public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation
public import Purelib.Geometry.Rational.Box.Interior
public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.InnerBoundary
import Purelib.Geometry.Rational.Affine
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Target
import Purelib.Geometry.Rational.Polygon.Collar
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # The named cap support contains the original balanced collar offsets -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Geometry
open Purelib.Geometry.Rational (Box)
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_eq_mul_pow quarterRadius_pos)
open Framed (ChartDomains)

variable {capSquare : Purelib.Geometry.Rational.Box}

variable {sheets : Nat}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : PuncturedFaces.CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start capSquare}

set_option cleanup.letToHave false in
/-- The complete balanced collar pays the actual squared offset radius. -/
private theorem width_paid (prepared : SeparatedBalancedPreparation cycle overlaps requested) :
    prepared.collar.width ^ 2 * 4 <
      fixedTolerance overlaps prepared.inner := by
  let balanced := prepared.localPreparation
  let scales := prepared.scales
  let step := (1 / 2 : Fraction.Rational) ^ balanced.1.2.2.val.depth
  let ratio := scales.ratio.val.val
  let path := balanced.2.1.val
  have pathDepth : path.sampling.depth = balanced.1.2.2.val.depth :=
    (congrArg (fun value : ParameterPath overlaps prepared.seed.budget => value.sampling.depth)
      balanced.2.1.property).trans
        (balanced.1.2.2.val.refineSeams.path_depth.trans balanced.1.2.2.val.refineSeams_depth)
  have stepRead : step ^ 2 = quarterRadius 1 path.sampling.depth :=
    (Dyadic.half_pow_sq balanced.1.2.2.val.depth).trans
      (((Fraction.Field.one_mul _).symm.trans (quarterRadius_eq_mul_pow 1 balanced.1.2.2.val.depth).symm).trans
        (congrArg (fun depth => quarterRadius 1 depth) pathDepth.symm))
  have widthRead : balanced.2.2.2.2.val.width = ratio * step := balanced.2.2.2.2.property.1
  have paid : 4 * ratio ^ 2 * quarterRadius 1 path.sampling.depth < scales.tolerance.val :=
    prepared.completed.2.2.property.2.2.1
  have productRead : balanced.2.2.2.2.val.width ^ 2 * 4 = 4 * ratio ^ 2 * quarterRadius 1 path.sampling.depth :=
    (congrArg (fun width : Fraction.Rational => width ^ 2 * 4) widthRead).trans
      ((show (ratio * step) ^ 2 * 4 = 4 * ratio ^ 2 * step ^ 2 by ring1).trans
        (congrArg (fun squared => 4 * ratio ^ 2 * squared) stepRead))
  exact productRead.trans_lt (paid.trans_eq scales.tolerance.property.2)

set_option cleanup.letToHave false in
/-- An original balanced inner vertex remains in a support with a full cap half-width of clearance.

The actual joined source vertex belongs to the original physical cap.
Its original positive quadrance floor bounds the retained displacement
tolerance from above. The same direction and width were used to build
the inner vertex, and the support accepts its exact offset.
-/
public theorem inner_vertex_in_support (prepared : SeparatedBalancedPreparation cycle overlaps requested)
    {support : Box} (strict : overlaps.cap.box.StrictInterior support)
    (gap : overlaps.cap.radius ≤ Box.Interior.strictBoxGap overlaps.cap.box support)
    (index : Fin prepared.polygon.joinedReadings.length) :
    support.Contains (prepared.collar.inner index) := by
  let balanced := prepared.localPreparation
  let polygon := prepared.polygon
  let collar := prepared.collar
  let directions := prepared.directions
  let entry := polygon.joinedReadings[index.val]'index.isLt
  let outer := entry.2.1.1
  have read : outer = entry.1.parameterEdge.1 := by
    have pair := polygon.joinedReadings_source (List.getElem_mem index.isLt)
    have parameter := congrArg (fun points : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical => points.1) pair
    exact parameter
  have inside : overlaps.cap.box.Contains outer :=
    (congrArg overlaps.cap.box.Contains read).mpr entry.1.parameter_endpoints_inside.1
  have lower : overlaps.parameters.lower ≤ Gaussian.Norm.Basic.normSq outer :=
    entry.1.source_lower.trans_eq (congrArg Gaussian.Norm.Basic.normSq read).symm
  have tolerance := fixedTolerance_le_winding overlaps prepared.inner
  have radiusBound := lower.trans (overlaps.cap.parameter_upper inside)
  have halfGap : fixedTolerance overlaps prepared.inner ≤
      (Box.Interior.strictBoxGap overlaps.cap.box support / 2) ^ 2 := by
    have sector : (2 * overlaps.cap.radius ^ 2) / 8 = (overlaps.cap.radius / 2) ^ 2 := by
      simp only [Purelib.Algebra.Field.ExplicitField.div_eq_mul_inv]
      have unit : (2 : Fraction.Rational) * 8⁻¹ = 2⁻¹ ^ 2 := by decide
      calc
        _ = overlaps.cap.radius ^ 2 * (2 * 8⁻¹) := by ring1
        _ = overlaps.cap.radius ^ 2 * 2⁻¹ ^ 2 := congrArg (fun value => overlaps.cap.radius ^ 2 * value) unit
        _ = _ := by ring1
    exact (tolerance.trans ((Field.divide_mono radiusBound (by decide)).trans_eq sector)).trans
      (Arithmetic.pow_le_pow_direct
        (Field.div_nonneg_direct overlaps.cap.radius_positive.le (by decide)) (Field.divide_mono gap (by decide)) 2)
  have directionBound : Gaussian.Norm.Basic.normSq (directions.get index).val ≤ 4 :=
    balanced.2.2.2.2.property.2.1 index
  have offset : Gaussian.Norm.Basic.normSq (collar.inner index - outer) <
      fixedTolerance overlaps prepared.inner := by
    rw [collar.inner_eq index, Rational.Polygon.Collar.point_normSq_sub]
    exact (Arithmetic.mul_le_mul_of_nonneg_left_direct directionBound
      (Arithmetic.sq_nonneg_direct collar.width)).trans_lt (width_paid prepared)
  exact Box.Interior.contains_of_normSq_sub_le_halfGap strict inside (offset.le.trans halfGap)

set_option cleanup.letToHave false in
/-- Unit interpolation stays in the same named support along the actual retained inner edge. -/
public theorem inner_edge_in_support (prepared : SeparatedBalancedPreparation cycle overlaps requested)
    {support : Box} (strict : overlaps.cap.box.StrictInterior support)
    (gap : overlaps.cap.radius ≤ Box.Interior.strictBoxGap overlaps.cap.box support)
    (index : Fin prepared.polygon.joinedReadings.length) {time : Fraction.Rational}
    (unit : 0 ≤ time ∧ time ≤ 1) :
    support.Contains (Collar.innerPoint prepared.polygon
      prepared.collar index time) := by
  let polygon := prepared.polygon
  let collar := prepared.collar
  let following := Fin.Cyclic.Successor.cyclicSuccessor polygon.joinedReadings_pos index
  have vertex (position : Fin polygon.joinedReadings.length) : support.Contains (collar.inner position) :=
    inner_vertex_in_support prepared strict gap position
  have inside := Box.contains_line (box := support) (start := collar.inner index) (finish := collar.inner following)
    (vertex index) (vertex following) unit
  exact (congrArg support.Contains (Collar.inner_point_eq polygon collar index time)).mpr inside

set_option cleanup.letToHave false in
/-- The original inner triangulation's exact face points remain inside the same named support.

Its stored face selects the original three inner vertices. Both unit
interpolations stay in the support that already contains those vertices.
-/
public theorem inner_face_in_support (prepared : SeparatedBalancedPreparation cycle overlaps requested)
    {support : Box} (strict : overlaps.cap.box.StrictInterior support)
    (gap : overlaps.cap.radius ≤ Box.Interior.strictBoxGap overlaps.cap.box support)
    {values : Data.Vector (Fin prepared.polygon.joinedReadings.length)
      (prepared.collar.count - 3 + 3)}
    (filled : InnerFilling prepared.polygon prepared.collar values)
    (face : Fin (prepared.collar.count - 3 + 1))
    {outer inner : Fraction.Rational} (outerUnit : 0 ≤ outer ∧ outer ≤ 1)
    (innerUnit : 0 ≤ inner ∧ inner ≤ 1) :
    support.Contains (InnerFilling.facePoint prepared.polygon
      prepared.collar filled face outer inner) := by
  let polygon := prepared.polygon
  let collar := prepared.collar
  let triangle := filled.val.1.val.faces face
  let first := collar.inner triangle.first
  let second := collar.inner triangle.second
  let third := collar.inner triangle.third
  let opposite := Rational.Affine.line second (third - second) inner
  have vertex (position : Fin polygon.joinedReadings.length) : support.Contains (collar.inner position) :=
    inner_vertex_in_support prepared strict gap position
  have oppositeInside : support.Contains opposite :=
    Box.contains_line (box := support) (start := second) (finish := third)
      (vertex triangle.second) (vertex triangle.third) innerUnit
  have inside := Box.contains_line (box := support) (start := first) (finish := opposite)
    (vertex triangle.first) oppositeInside outerUnit
  exact (congrArg support.Contains (InnerFilling.facePoint_eq polygon collar filled face outer inner)).mpr inside

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
