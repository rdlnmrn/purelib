module

public import Purelib.Riemann.RootContinuation.CoherentRoot.Refinement
public import Purelib.Riemann.RootContinuation.CoherentRoot.Polynomial
import Purelib.Geometry.Rational.Box.Interior
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Refine one original root beyond its already supplied sample floor into a containing box -/

namespace Purelib.Riemann.RootContinuation.CoherentRoot.CertifiedName.Resampling

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic (pow_pos_direct pow_le_pow_direct)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Interior
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.RootIsolation.Track.Basic (WindingOneTrack)

/-- Every point in the inner box retains at least the common four-side gap in the outer box. -/
private theorem strictBoxGap_le_strictCoordinateGap {inner outer : Box} {point : Canonical}
    (inside : inner.Contains point) :
    strictBoxGap inner outer ≤ strictCoordinateGap outer point := by
  unfold strictBoxGap strictCoordinateGap
  exact Basic.min_le_min (Arithmetic.sub_le_sub_right_direct inside.1 outer.xLower)
    (Basic.min_le_min (Arithmetic.sub_le_sub_left_direct inside.2.1 outer.xUpper)
      (Basic.min_le_min (Arithmetic.sub_le_sub_right_direct inside.2.2.1 outer.yLower)
        (Arithmetic.sub_le_sub_left_direct inside.2.2.2 outer.yUpper)))

variable {polynomial : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack polynomial ambient}
  {root : CertifiedName track} {output : {value : GeometricApproximation // value = root.geometric}}
  {target : Rational} {start : Nat}

set_option cleanup.letToHave false in
/-- Use one cached state of the actual root's resampling to refine a strictly containing outer box.

Every original resampled point lies in the inner box. Its common positive
side gap pays a squared-diagonal request beyond the already retained floor.
The returned state and index belong to that same original root cache.
-/
public def prepareInside (retained : root.Resampling output target start) (inner outer : Box)
    (strict : inner.StrictInterior outer) (inside : ∀ index, inner.Contains (retained.samples.val.sample index)) :
    {selected : CoherentRoot.Refinement root retained.request.stage // selected.current.box.Refines outer} := by
  let gap := strictBoxGap inner outer
  have positive : 0 < gap := strictBoxGap_pos strict
  let selected := CoherentRoot.Refinement.ofTarget root retained.request.stage (gap ^ 2) (pow_pos_direct positive 2)
  let point := retained.samples.val.sample selected.index
  have sampleRead : point = selected.current.box.anchor :=
    (retained.sample_eq selected.index).trans
      ((congrArg (fun n => output.val.sample n)
        ((Nat.Order.max_eq_natMax _ _).trans (Nat.max_eq_right selected.index_ge))).trans
        ((congrArg (fun value => value.sample selected.index) output.property).trans
          ((root.sample_stateAt selected.index).trans (congrArg (fun state => state.box.anchor)
            selected.current_eq.symm))))
  have member : selected.current.box.Contains point :=
    (congrArg selected.current.box.Contains sampleRead).mpr selected.current.box.contains_anchor
  have inInner := inside selected.index
  have inOuter : outer.StrictContains point :=
    ⟨strict.left.trans_le inInner.1, inInner.2.1.trans_lt strict.right,
      strict.bottom.trans_le inInner.2.2.1, inInner.2.2.2.trans_lt strict.top⟩
  have cost : selected.current.box.diagonalSq < gap ^ 2 :=
    selected.diagonal_lt.trans_eq (CoherentRoot.Refinement.ofTarget_targetSq root _ _ _)
  have radius := pow_le_pow_direct positive.le (strictBoxGap_le_strictCoordinateGap inInner) 2
  exact ⟨selected, refines_of_diagonal_lt_gap member inOuter (cost.trans_le radius)⟩

end Purelib.Riemann.RootContinuation.CoherentRoot.CertifiedName.Resampling
