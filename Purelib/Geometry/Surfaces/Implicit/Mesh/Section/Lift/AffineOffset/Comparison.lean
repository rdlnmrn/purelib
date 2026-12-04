module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.AffineOffset
public import Purelib.Geometry.Surfaces.Implicit.Jet.Polynomial
import Purelib.Geometry.Surfaces.Implicit.Segment
import Purelib.Tactic.Ring

/-! # Signed ambient and derivative intervals for two native sample fibers -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CrossingSample

open Purelib.Data.Fin (divNat)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Arithmetic (addConstant addConstant_contains hull hull_contains_left hull_contains_right sub sub_contains)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {firstInput lastInput : SectionInput box} {equation : Sparse Rational 3}
  {firstPrepared : Prepared firstInput equation} {lastPrepared : Prepared lastInput equation}
  {firstFace : Fin firstPrepared.flat.faceCount} {lastFace : Fin lastPrepared.flat.faceCount}
  {firstWeights lastWeights : Fin 3 → Rational}
  {first : FaceLift firstPrepared firstFace firstWeights} {last : FaceLift lastPrepared lastFace lastWeights}
  {firstDepth lastDepth : Nat}
  {firstRanges : DerivativeRanges equation (firstInput.partition.leaves.get (divNat first.cell))}
  {lastRanges : DerivativeRanges equation (lastInput.partition.leaves.get (divNat last.cell))}

set_option genInjectivity false in
/-- The native samples and their signed displacement lie in retained original intervals.

The first enclosure contains both original endpoint evaluations. The
coordinate displacement interval pays their difference before taking
an absolute value.
-/
public structure AffinePair (left : first.CrossingSample firstDepth) (right : last.CrossingSample lastDepth) where
  /-- The common ambient enclosure of the actual two native samples. -/
  ambient : Box
  /-- The signed last-minus-first interval at each original axis. -/
  displacement : Fin 3 → Bounds
  /-- The original first point lies in the common enclosure. -/
  left_inside : ambient.Contains left.point
  /-- The original last point lies in the same enclosure. -/
  right_inside : ambient.Contains right.point
  /-- Each signed displacement encloses the corresponding difference of actual original coordinates. -/
  displacement_contains : ∀ axis, (displacement axis).Contains (right.point axis - left.point axis)

/-- Compare both original native lift samples by their affine seeds and their own paid displacements.

The common box is the hull of the two anchored spatial intervals. The
signed difference uses the exact difference of the actual affine seeds,
followed by the interval difference of their offset bands.
-/
public def affinePair (left : first.CrossingSample firstDepth)
    (right : last.CrossingSample lastDepth) : AffinePair left right := by
  let source := spatialCoordinate (firstPrepared.linearPosition firstFace firstWeights)
  let target := spatialCoordinate (lastPrepared.linearPosition lastFace lastWeights)
  let firstOffsets := left.affinePointOffsets
  let lastOffsets := right.affinePointOffsets
  let leftAxes := fun axis => addConstant (firstOffsets axis) (source axis)
  let rightAxes := fun axis => addConstant (lastOffsets axis) (target axis)
  let difference := fun axis => addConstant (sub (lastOffsets axis) (firstOffsets axis)) (target axis - source axis)
  refine ⟨⟨fun axis => hull (leftAxes axis) (rightAxes axis)⟩, difference, ?_, ?_, ?_⟩
  · intro axis
    apply hull_contains_left
    have known := addConstant_contains (firstOffsets axis) (source axis) (left.affinePointOffsets_contains axis)
    exact (show left.point axis - source axis + source axis = left.point axis by ring1) ▸ known
  · intro axis
    apply hull_contains_right
    have known := addConstant_contains (lastOffsets axis) (target axis) (right.affinePointOffsets_contains axis)
    exact (show right.point axis - target axis + target axis = right.point axis by ring1) ▸ known
  · intro axis
    have paid := sub_contains (right.affinePointOffsets_contains axis) (left.affinePointOffsets_contains axis)
    have shifted := addConstant_contains (sub (lastOffsets axis) (firstOffsets axis))
      (target axis - source axis) paid
    exact (show (right.point axis - target axis - (left.point axis - source axis)) + (target axis - source axis) =
      right.point axis - left.point axis by ring1) ▸ shifted

/-- The paired signed displacement adds the exact original affine step difference once. -/
public theorem affinePair_displacement (left : first.CrossingSample firstDepth)
    (right : last.CrossingSample lastDepth) (axis : Fin 3) :
    (left.affinePair right).displacement axis =
      addConstant (sub (right.affinePointOffsets axis) (left.affinePointOffsets axis))
        (spatialCoordinate (lastPrepared.linearPosition lastFace lastWeights) axis -
          spatialCoordinate (firstPrepared.linearPosition firstFace firstWeights) axis) := (rfl)

namespace AffinePair

variable {left : first.CrossingSample firstDepth} {right : last.CrossingSample lastDepth}

/-- A signed change allowance for any original polynomial on the common retained spatial enclosure. -/
public def polynomialChange (pair : AffinePair left right) (polynomial : Sparse Rational 3) : Bounds :=
  (SecantRanges.ofEquation polynomial pair.ambient).directional pair.displacement

/-- The retained secant bands enclose the signed change between the actual original sample points. -/
public theorem polynomialChange_contains (pair : AffinePair left right) (polynomial : Sparse Rational 3) :
    (pair.polynomialChange polynomial).Contains (polynomial.eval right.point - polynomial.eval left.point) := by
  let secants := SecantRanges.ofEquation polynomial pair.ambient
  rcases secants.coordinateFactors pair.left_inside pair.right_inside with ⟨factors, members, read⟩
  exact read.symm ▸ secants.directional_contains pair.displacement_contains members

/-- The same signed interval pays the two original cached ambient first derivatives. -/
public theorem gradientChange_contains (pair : AffinePair left right)
    (firstDerivatives : DerivativeRanges equation (firstInput.partition.leaves.get (divNat first.cell)))
    (lastDerivatives : DerivativeRanges equation (lastInput.partition.leaves.get (divNat last.cell))) (axis : Fin 3) :
    (pair.polynomialChange (equation.coordinateDerivative axis)).Contains
      ((lastDerivatives.polynomials.get axis).eval right.point -
        (firstDerivatives.polynomials.get axis).eval left.point) := by
  rw [firstDerivatives.polynomials_eq axis, lastDerivatives.polynomials_eq axis]
  exact pair.polynomialChange_contains _

/-- The original signed spatial interval pays every original independently cached Hessian entry. -/
public theorem hessianChange_contains (pair : AffinePair left right)
    (firstJet : PolynomialJet firstRanges) (lastJet : PolynomialJet lastRanges) (row column : Fin 3) :
    (pair.polynomialChange ((equation.coordinateDerivative row).coordinateDerivative column)).Contains
      (((lastJet.seconds.get row).get column).eval right.point -
        ((firstJet.seconds.get row).get column).eval left.point) := by
  rw [firstJet.second_original row column, lastJet.second_original row column]
  exact pair.polynomialChange_contains _

end AffinePair
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CrossingSample
