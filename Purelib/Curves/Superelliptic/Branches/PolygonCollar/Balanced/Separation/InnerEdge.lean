module

public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation
public import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Curves.Superelliptic.Branches.Polygon.Directions.Balanced
import Purelib.Geometry.Rational.Polygon.Collar.Strip
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Topology.Chain.PathBoundary.Cyclic
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # The short inner side of the actual balanced annular collar -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Framed (ChartDomains)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_eq_mul_pow)
open Purelib.Data.Fin.Cyclic
open Purelib.Geometry.Rational

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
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
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

variable {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
  {square : Geometry.Rational.Box}
  {overlaps : BranchOverlaps cycle start square}

/-- The depth-independent coefficient bounding the retained inner edge lengths. -/
@[expose] public def innerSecantCoefficient (G : SeparatedBalancedPreparation cycle overlaps requested) :
    Fraction.Rational :=
  (3 / 4) * (2 * G.localPreparation.balanced.1.val + 4)

/-- The short-side scale of each original inner annular edge. -/
@[expose] public def innerSecantScale (G : SeparatedBalancedPreparation cycle overlaps requested) :
    Fraction.Rational :=
  G.innerSecantCoefficient * (1 / 2 : Fraction.Rational) ^ G.retainedPath.sampling.depth

/-- The actual inner short-side scale is nonnegative. -/
public theorem innerSecantScale_nonnegative (G : SeparatedBalancedPreparation cycle overlaps requested) :
    0 ≤ G.innerSecantScale := by
  have movement : 0 ≤ 2 * G.localPreparation.balanced.1.val + 4 :=
    (Arithmetic.add_pos_of_nonneg_of_pos_direct
      (Arithmetic.mul_nonneg_direct (by decide) G.localPreparation.balanced.1.property.1.le) (by decide)).le
  exact Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide) movement)
    (Arithmetic.pow_nonneg_direct (by decide) _)

/-- The rational inner coefficient pays the original squared bound. -/
private theorem inner_square_payment {movement step : Fraction.Rational} (movementLower : 4 ≤ movement) :
    9 * movement * step ^ 2 ≤ ((3 / 4 : Fraction.Rational) * movement * step) ^ 2 * 4 := by
  have movementNonnegative := (show (0 : Fraction.Rational) ≤ 4 by decide).trans movementLower
  have larger : 4 * movement ≤ movement * movement :=
    Arithmetic.mul_le_mul_of_nonneg_right_direct movementLower movementNonnegative
  have first : (9 : Fraction.Rational) = (9 / 4) * 4 := by decide
  have second : (9 / 4 : Fraction.Rational) = (3 / 4) ^ 2 * 4 := by decide
  calc
    _ = (9 / 4 : Fraction.Rational) * (4 * movement) * step ^ 2 :=
      (congrArg (fun c => c * movement * step ^ 2) first).trans (by ring1)
    _ ≤ (9 / 4 : Fraction.Rational) * (movement * movement) * step ^ 2 :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct larger (by decide)) (Arithmetic.sq_nonneg_direct step)
    _ = _ := (congrArg (fun c => c * (movement * movement) * step ^ 2) second).trans (by ring1)

set_option cleanup.letToHave false in
/-- The actual inner side of each originally retained annular row has dyadic short length.

The original joined cache supplies the retargeted outer endpoints. Its
retained directions and proportional width supply the two inner points.
-/
public theorem innerSecant_normSq (G : SeparatedBalancedPreparation cycle overlaps requested)
    (index : Fin G.polygon.joinedReadings.length) :
    let polygon := G.polygon
    let collar := G.collar
    normSq (Collar.innerPoint polygon collar index 1 - Collar.innerPoint polygon collar index 0) ≤
      G.innerSecantScale ^ 2 := by
  intro polygon collar
  let prep := G.localPreparation
  let actual := prep.1.2.2.val
  let path := prep.2.1.val
  let bank := prep.2.2.2.1
  let scales := G.scales
  let length := scales.length.val
  let ratio := scales.ratio.val.val
  let coefficient := prep.1.1.val
  let movement := 2 * coefficient + 4
  let squared := quarterRadius 1 path.sampling.depth
  let step := (1 / 2 : Fraction.Rational) ^ path.sampling.depth
  let next := Successor.cyclicSuccessor polygon.joinedReadings_pos index
  let entry := polygon.joinedReadings[index.val]'index.isLt
  let first := entry.2.1.1
  let last := entry.2.2.1
  let firstDir := (bank.get index).val
  let lastDir := (bank.get next).val
  have lengthPositive := scales.length.property.1
  have lengthEq := scales.length.property.2.trans
    (Collar.lengthFloor_eq overlaps G.samplingPreparation.sampling G.initial)
  have lengthBound : length ≤ 1 := lengthEq.trans_le (Basic.min_le_left _ _)
  have ratioBound : ratio ≤ length / 80 := scales.ratio.property.1.trans_le
    (Collar.widthRatio_bounds lengthPositive scales.clearance.property.1).2.1
  have ratioPaid : 80 * ratio ≤ length :=
    (show 80 * ratio = ratio * 80 by ring1).trans_le
      ((Field.le_div_iff_pos (Fraction.Cast.Order.natCast_pos_direct (n := 80) (by decide))).mp ratioBound)
  have pathDepth : path.sampling.depth = actual.depth :=
    (congrArg (fun value : ParameterPath overlaps G.samplingPreparation.budget => value.sampling.depth)
      prep.2.1.property).trans (actual.refineSeams.path_depth.trans actual.refineSeams_depth)
  have width : collar.width = ratio * step := prep.2.2.2.2.property.1.trans
    (congrArg (fun depth => ratio * (1 / 2 : Fraction.Rational) ^ depth) pathDepth.symm)
  have residual : quarterRadius 1 path.sampling.stage + quarterRadius 1 path.sampling.stage ≤ squared ^ 2 :=
    Eq.mp (congrArg (fun value : ParameterPath overlaps G.samplingPreparation.budget =>
      quarterRadius 1 value.sampling.stage + quarterRadius 1 value.sampling.stage ≤
        (quarterRadius 1 value.sampling.depth) ^ 2) prep.2.1.property.symm) actual.refineSeams.path_residual_paid.le
  have seam : path.seamAccuracy ≤ squared ^ 2 :=
    ((congrArg (fun value : ParameterPath overlaps G.samplingPreparation.budget => value.seamAccuracy)
      prep.2.1.property).trans actual.refineSeams.path_seamAccuracy).trans_le
        (actual.refineSeams_accuracy_le.trans_eq
          (congrArg (fun depth => (quarterRadius 1 depth) ^ 2) pathDepth.symm))
  have coefficientNonnegative := prep.1.1.property.1.le
  have bounded (packet : Fin cycle.edges.length) : actual.coefficient packet ≤ coefficient :=
    prep.1.coefficient_le packet
  have edge : normSq (last - first) ≤ movement * squared :=
    Polygon.joined_edge_upper actual polygon coefficientNonnegative bounded residual seam (List.getElem_mem index.isLt)
  have movementLower : 4 ≤ movement :=
    (show (4 : Fraction.Rational) = 0 + 4 by ring1).trans_le
      (Arithmetic.add_le_add_right_direct (Arithmetic.mul_nonneg_direct (by decide) coefficientNonnegative) 4)
  have stepSquared : step ^ 2 = squared :=
    (Dyadic.half_pow_sq path.sampling.depth).trans
      (((Fraction.Field.one_mul _).symm.trans (quarterRadius_eq_mul_pow 1 path.sampling.depth).symm))
  have pureBound := Purelib.Geometry.Rational.Polygon.Collar.inner_edge_bound first last firstDir lastDir
    lengthBound stepSquared (Arithmetic.pow_pos_direct (by decide) _) scales.ratio.val.property.1.le ratioPaid
    movementLower edge (prep.2.2.2.2.property.2.1 index) (prep.2.2.2.2.property.2.1 next)
  have shared : last = (polygon.joinedReadings[next.val]'next.isLt).2.1.1 :=
    congrArg Prod.fst (polygon.joined_closed.cyclic_get polygon.joinedReadings_pos index)
  let offset := Purelib.Geometry.Rational.Polygon.Collar.point
  have firstRead : Collar.innerPoint polygon collar index 0 = offset first firstDir (ratio * step) :=
    (Collar.inner_point_eq polygon collar index 0).trans ((Affine.line_zero _ _).trans
      ((collar.inner_eq index).trans (congrArg (offset first firstDir) width)))
  have lastRead : Collar.innerPoint polygon collar index 1 = offset last lastDir (ratio * step) :=
    (Collar.inner_point_eq polygon collar index 1).trans ((Affine.line_one _ _).trans
      ((collar.inner_eq next).trans
        ((congrArg (fun source => offset source lastDir collar.width) shared.symm).trans
          (congrArg (offset last lastDir) width))))
  have read := congrArg₂ (fun target source => normSq (target - source)) lastRead firstRead
  have scaleRead : G.innerSecantScale = (3 / 4 : Fraction.Rational) * movement * step := rfl
  apply Arithmetic.le_of_mul_le_mul_right_direct (c := (4 : Fraction.Rational)) _ (by decide)
  calc
    _ = 4 * normSq (Collar.innerPoint polygon collar index 1 - Collar.innerPoint polygon collar index 0) := by ring1
    _ ≤ 9 * movement * squared := (congrArg (fun value => 4 * value) read).trans_le pureBound
    _ = 9 * movement * step ^ 2 := congrArg (fun value => 9 * movement * value) stepSquared.symm
    _ ≤ G.innerSecantScale ^ 2 * 4 := (inner_square_payment movementLower).trans_eq
      (congrArg (fun scale => scale ^ 2 * 4) scaleRead.symm)

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
