module

public import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.Triangle.Footprint.Sheets
import Purelib.Data.List.OfFn.Basic

/-! # The original bounded rows of the saved clipping columns -/

namespace Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.PreparedTriangle.DescendantFootprint

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region (Budget)
open Purelib.Roots.Power.Frame.Preparation.Region.Budget (Mesh)
open Purelib.Roots.Power.Frame.Preparation.Region.Budget.Mesh (Coordinates)

variable {polynomial : CoefficientPolynomial} {box : Box} {primitive : DensePrimitive polynomial box}
  {center reading : Canonical} {radius epsilon : Rational}
  {defining : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell defining ambient}
  {clearance : Clearance.Box.Region.RegionClearance defining cell.box}
  {coarseBudget fineBudget : Budget cell clearance degree} {coarse : Mesh coarseBudget} {fine : Mesh fineBudget}
  {saved : PreparedTriangle primitive center radius epsilon reading} {extra : Nat}
  {depthRead : fineBudget.depth = coarseBudget.depth + extra}

variable {parent : Fin coarse.leaves.length}

/-- An actual clipping column reads the original row offset plus its bounded child position. -/
public theorem targetRow_value (footprint : DescendantFootprint saved coarse fine extra depthRead parent)
    (coordinates : Coordinates fine) (index : Fin footprint.1.val.length) :
    (targetRow footprint coordinates index).val = parent.val * (4 ^ extra) + index.val := by
  let read := coarse.descendantLeaf fine extra depthRead parent
  have listRead : footprint.1.val = List.ofFn read :=
    footprint.1.property.trans (coarse.descendantLeaves_eq fine extra depthRead parent)
  have count := (congrArg List.length listRead).trans OfFn.Basic.length_ofFn
  let child : Fin (4 ^ extra) := Fin.cast count index
  have bound : child.val < (List.ofFn read).length := index.isLt.trans_eq (congrArg List.length listRead)
  have original : (footprint.1.val[index.val]'index.isLt) = read child :=
    (getElem_congr listRead rfl index.isLt).trans (OfFn.Basic.getElem_ofFn read child bound)
  exact congrArg Fin.val original

/-- Distinct saved clipping columns address distinct rows of the actual fine coordinate bank. -/
public theorem targetRow_injective (footprint : DescendantFootprint saved coarse fine extra depthRead parent)
    (coordinates : Coordinates fine) {first last : Fin footprint.1.val.length}
    (same : targetRow footprint coordinates first = targetRow footprint coordinates last) : first = last :=
  Fin.ext (Nat.add_left_cancel ((targetRow_value footprint coordinates first).symm.trans
    ((congrArg Fin.val same).trans (targetRow_value footprint coordinates last))))

end Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.PreparedTriangle.DescendantFootprint
