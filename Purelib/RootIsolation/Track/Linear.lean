module

public import Purelib.RootIsolation.Track.Basic
public import Purelib.RootIsolation.Owner.Local.Basic
public import Purelib.Polynomial.Dense.Gaussian.Linear.Translated
public import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
import Purelib.Polynomial.Winding.Affine.Interior
import Purelib.Polynomial.Winding.Box.Affine
import Purelib.Polynomial.Winding.Box.Global
import Purelib.Polynomial.Clearance.Box.Boundary.Basic
import Purelib.Polynomial.Clearance.Box.Boundary.Translated
import Purelib.Polynomial.Clearance.Box.Boundary.RootRadius
import Purelib.Polynomial.Clearance.Box.Line.Translated
import Purelib.RootIsolation.State.WindingOne.Basic
import Purelib.Geometry.Rational.Box.Interior
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Polynomial.Dense.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field

/-! Exact linear winding tracks retain the original translated-coordinate
polynomial and coefficient square. Every request constructs an explicit
smaller rational square about its same exact zero, with original winding,
clearance, line witnesses and strict nesting certificates.
-/

public section

namespace Purelib.RootIsolation.Track.Linear

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Refinement
open Purelib.RootIsolation.State.WindingOne.Basic (WindingOneState)
open Purelib.RootIsolation.Track.Basic (WindingOneTrack)
open Purelib.RootIsolation.Owner.Local.Basic (LocalOwner)
open Purelib.Polynomial.Dense.Gaussian.Linear
open Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box (largeSquareBox largeSquareBox_proper)
open Purelib.Polynomial.Clearance.Box

/-- Complete the same retained linear owner with its original ambient line witnesses.

The supplied owner keeps its actual box, properness, boundary clearance
and winding four. Nonzero winding gives the strict root-side gaps needed
for the four ambient line certificates.
-/
private def state (root : Canonical) (owner : LocalOwner (Translated.translatedCoordinate root))
    {ambient : Box} (refines : owner.box.Refines ambient) :
    WindingOneState (Translated.translatedCoordinate root) ambient := by
  let box := owner.box
  have inside := Polynomial.Winding.Affine.Interior.strictContains_of_winding_ne_zero root
    owner.proper owner.clearance (fun zero =>
      (show (4 : Int) ≠ 0 by decide) (owner.rawWindingFour.symm.trans zero))
  have leftApart : box.xLower ≠ root.re := by
    intro equal
    have selfLess : box.xLower < box.xLower :=
      Eq.mp (congrArg (fun coordinate => box.xLower < coordinate) equal.symm) inside.1
    exact selfLess.2 (Fraction.Order.Basic.le_refl _)
  have rightApart : box.xUpper ≠ root.re := by
    intro equal
    have selfLess : box.xUpper < box.xUpper :=
      Eq.mp (congrArg (fun coordinate => coordinate < box.xUpper) equal.symm) inside.2.1
    exact selfLess.2 (Fraction.Order.Basic.le_refl _)
  have bottomApart : box.yLower ≠ root.im := by
    intro equal
    have selfLess : box.yLower < box.yLower :=
      Eq.mp (congrArg (fun coordinate => box.yLower < coordinate) equal.symm) inside.2.2.1
    exact selfLess.2 (Fraction.Order.Basic.le_refl _)
  have topApart : box.yUpper ≠ root.im := by
    intro equal
    have selfLess : box.yUpper < box.yUpper :=
      Eq.mp (congrArg (fun coordinate => coordinate < box.yUpper) equal.symm) inside.2.2.2
    exact selfLess.2 (Fraction.Order.Basic.le_refl _)
  exact
    { box := box
      refinesAmbient := refines
      proper := owner.proper
      clearance := owner.clearance
      rawWindingFour := owner.rawWindingFour
      ambientLeftClearance := Line.Translated.translatedCoordinate_verticalLineClearance root ambient
        box.xLower leftApart
      ambientRightClearance := Line.Translated.translatedCoordinate_verticalLineClearance root ambient
        box.xUpper rightApart
      ambientBottomClearance := Line.Translated.translatedCoordinate_horizontalLineClearance root ambient
        box.yLower bottomApart
      ambientTopClearance := Line.Translated.translatedCoordinate_horizontalLineClearance root ambient
        box.yUpper topApart }

/-- Refine any original linear winding-one state around its same exact zero at the supplied accuracy.

Nonzero winding locates that zero strictly in the current box. The minimum
of its actual side gap and request, divided by four, supplies a positive
strictly interior square. Its exact diagonal pays the unchanged request.
-/
private def refinement (root : Canonical) {ambient : Box}
    (current : WindingOneState (Translated.translatedCoordinate root) ambient)
    (epsilon : Fraction.Rational) (positive : 0 < epsilon) :
    {next : WindingOneState (Translated.translatedCoordinate root) ambient //
      next.box.StrictInterior current.box ∧ next.box.diagonalSq ≤ epsilon ^ 2} := by
  have inside := Polynomial.Winding.Affine.Interior.strictContains_of_winding_ne_zero root
    current.proper current.clearance (fun zero =>
      (show (4 : Int) ≠ 0 by decide) (current.rawWindingFour.symm.trans zero))
  let gap := Box.Interior.strictCoordinateGap current.box root
  have gapPositive : 0 < gap := Box.Interior.strictCoordinateGap_pos inside
  let request := min epsilon gap
  have requestPositive : 0 < request := Fraction.Order.Basic.lt_min positive gapPositive
  have twoPositive : (0 : Fraction.Rational) < 2 :=
    Fraction.Cast.Order.natCast_pos_direct (n := 2) (by decide)
  have fourPositive : (0 : Fraction.Rational) < 4 :=
    Fraction.Cast.Order.natCast_pos_direct (n := 4) (by decide)
  have radiusPositive : 0 < request / 4 := Fraction.Order.Field.div_pos_direct requestPositive fourPositive
  have quarterLeHalf : request / 4 ≤ request / 2 :=
    Fraction.Order.Field.div_le_div_of_nonneg_left_direct requestPositive.1 twoPositive
      (Fraction.Cast.Order.natCast_le_direct (m := 2) (n := 4) (by decide))
  have radiusSmall : request / 4 < gap :=
    (quarterLeHalf.trans_lt (Fraction.Order.Field.half_lt_self requestPositive)).trans_le
      (Fraction.Order.Basic.min_le_right epsilon gap)
  let square := Box.Square.Centered.Affine.centeredSquare root (request / 4) radiusPositive.1
  have strict : square.StrictInterior current.box :=
    Box.Interior.centeredBox_strictInterior radiusPositive.1 radiusSmall
  let owner : LocalOwner (Translated.translatedCoordinate root) :=
    { box := square
      proper := Box.Square.Centered.centeredSquare_proper root radiusPositive
      clearance := Boundary.Translated.translatedCoordinate_boundaryClearance root radiusPositive
      rawWindingFour := Polynomial.Winding.Box.Affine.quadrupledBoxWinding_translatedCoordinate_centeredSquare
        root radiusPositive }
  let next := state root owner ((StrictInterior.refines strict).trans current.refinesAmbient)
  have diagonal : square.diagonalSq = request ^ 2 / 2 :=
    Box.Square.Centered.epsilonBox_diagonalSq root request requestPositive
  have accuracy : square.diagonalSq ≤ epsilon ^ 2 :=
    diagonal.trans_le (Fraction.Order.Basic.le_trans _ _ _
      (Fraction.Order.Field.half_lt_self
        (Fraction.Order.Arithmetic.pow_pos_direct requestPositive 2)).1
      (Fraction.Order.Arithmetic.pow_le_pow_direct requestPositive.1
        (Fraction.Order.Basic.min_le_left epsilon gap) 2))
  exact ⟨next, strict, accuracy⟩

/-- Complete a retained local linear owner to the original total winding track in its supplied ambient.

The initial state keeps the owner's exact box and boundary clearance.
Every later request uses the same displayed zero and the actual current
state, with strict nesting and the supplied accuracy bound.
-/
def ofOwner (root : Canonical) (owner : LocalOwner (Translated.translatedCoordinate root))
    {ambient : Box} (refines : owner.box.Refines ambient) :
    WindingOneTrack (Translated.translatedCoordinate root) ambient :=
  { initial := state root owner refines
    refine := fun current epsilon positive => (refinement root current epsilon positive).val
    nested := fun current epsilon positive =>
      StrictInterior.refines ((refinement root current epsilon positive).property.1)
    strict := fun current epsilon positive => (refinement root current epsilon positive).property.1
    accurate := fun current epsilon positive => (refinement root current epsilon positive).property.2 }

/-- The completed linear track retains its supplied original owner's box and clearance bound. -/
theorem ofOwner_initial (root : Canonical) (owner : LocalOwner (Translated.translatedCoordinate root))
    {ambient : Box} (refines : owner.box.Refines ambient) :
    (ofOwner root owner refines).initial.box = owner.box ∧
      (ofOwner root owner refines).initial.clearance.bound = owner.clearance.bound := ⟨rfl, rfl⟩

/-- Construct the original total winding track of the exact linear factor on its coefficient square.

The original global winding and clearance construct the initial local
owner internally. Each refinement uses the same exact zero and actual
current state. No nonlinear isolation input, supplied track or caller root
certificate is used.
-/
def ofRoot (root : Canonical) :
    WindingOneTrack (Translated.translatedCoordinate root)
      (largeSquareBox (Translated.translatedCoordinate root)) := by
  let polynomial := Translated.translatedCoordinate root
  let ambient := largeSquareBox polynomial
  have degree : polynomial.natDegree = 1 := rfl
  have positive : 0 < polynomial.natDegree := degree.symm ▸ Nat.zero_lt_succ 0
  let clearance := Boundary.RootRadius.largeSquare_boundaryClearance positive
  have winding : Polynomial.Winding.Box.Basic.quadrupledBoxWinding polynomial ambient = 4 :=
    (Polynomial.Winding.Box.Global.quadrupledBoxWinding_largeSquare_eq_degree positive).trans
      (congrArg (fun count : Nat => (4 : Int) * count) degree)
  let owner : LocalOwner polynomial :=
    { box := ambient
      proper := largeSquareBox_proper polynomial
      clearance := clearance
      rawWindingFour := winding }
  exact ofOwner root owner (Box.refines_refl ambient)

/-- The automatic linear track starts on the same original coefficient-computed square. -/
theorem ofRoot_initial_box (root : Canonical) :
    (ofRoot root).initial.box = largeSquareBox (Translated.translatedCoordinate root) := by
  unfold ofRoot
  exact (ofOwner_initial root _ _).1

end Purelib.RootIsolation.Track.Linear
