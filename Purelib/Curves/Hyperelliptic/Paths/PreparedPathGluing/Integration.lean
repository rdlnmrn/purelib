module

public import Purelib.Curves.Hyperelliptic.Paths.PreparedPathGluing
public import Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels.Integration
public import Purelib.Integration.Polynomial.Gaussian.Path.Basic
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.List.Append

/-! Additivity of retained integration models under prepared-path concatenation. -/

public section

namespace Purelib.Curves.Hyperelliptic.Paths.PreparedPathGluing

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels
open Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels.PreparedPath
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Geometry (ClearPath)

open Purelib in
open Purelib.Curves.Hyperelliptic.Differentials in
open Purelib.Data.Rat in
open Purelib.Polynomial in
/-- The real integral lower reading is additive under owner-aligned prepared-path concatenation. -/
theorem append_integralRealLower {genus : Nat}
    (curve : Curves.Hyperelliptic.Basic.HyperellipticCurve genus) (differential : Basic.Differential genus) (sheet : Fin
      2)
    {ambient : Box} {start middle finish : Gaussian}
    {left : Polynomial.Geometry.ClearPath curve.polynomial ambient start middle} {right : Polynomial.Geometry.ClearPath
      curve.polynomial ambient middle finish}
    {owner : Owner (curve.polynomial.eval start)}
    (first : PreparedPath left owner) (second : PreparedPath right (finishOwner first)) :
    (append first second).integralRealLower curve differential sheet =
      first.integralRealLower curve differential sheet + second.integralRealLower curve differential sheet := by
  induction first with
  | nil =>
      change second.integralRealLower curve differential sheet = 0 + second.integralRealLower curve differential sheet
      exact (_root_.zero_add _).symm
  | cons head tail owner within preparedHead preparedTail ih =>
      change preparedHead.integralRealLower curve differential sheet +
        (append preparedTail second).integralRealLower curve differential sheet = _
      rw [ih second]
      change _ = (preparedHead.integralRealLower curve differential sheet +
        preparedTail.integralRealLower curve differential sheet) + second.integralRealLower curve differential sheet
      exact (Fraction.Field.add_assoc _ _ _).symm

open Purelib in
open Purelib.Curves.Hyperelliptic.Differentials in
open Purelib.Polynomial in
open Purelib.Data.List in
/-- Certifying the prepared concatenation gives exactly the concatenation of the original certified cell lists.

Finite induction retains each original head cell and the same prepared tail. Structural list associativity compares
their ordered certified cells without replacing either prepared owner handoff. -/
theorem append_certify_cells {genus : Nat}
    (curve : Curves.Hyperelliptic.Basic.HyperellipticCurve genus) (differential : Basic.Differential genus) (sheet : Fin
      2)
    {ambient : Box} {start middle finish : Gaussian}
    {left : Polynomial.Geometry.ClearPath curve.polynomial ambient start middle} {right : Polynomial.Geometry.ClearPath
      curve.polynomial ambient middle finish}
    {owner : Owner (curve.polynomial.eval start)}
    (first : PreparedPath left owner) (second : PreparedPath right (finishOwner first)) :
    (certify curve differential sheet (append first second)).cells =
      (certify curve differential sheet first).cells ++ (certify curve differential sheet second).cells := by
  induction first with
  | nil => rfl
  | cons head tail owner within preparedHead preparedTail ih =>
      change _ ++ (certify curve differential sheet (append preparedTail second)).cells =
        (_ ++ (certify curve differential sheet preparedTail).cells) ++ (certify curve differential sheet second).cells
      rw [ih second, Append.append_assoc]
      rfl

open Purelib in
open Purelib.Curves.Hyperelliptic.Differentials in
open Purelib.Integration.Polynomial.Gaussian.Path in
open Purelib.Polynomial in
/-- The certified path model's integral sample is additive under owner-aligned prepared concatenation. -/
theorem append_integralSample {genus : Nat}
    (curve : Curves.Hyperelliptic.Basic.HyperellipticCurve genus) (differential : Basic.Differential genus) (sheet : Fin
      2)
    {ambient : Box} {start middle finish : Gaussian}
    {left : Polynomial.Geometry.ClearPath curve.polynomial ambient start middle} {right : Polynomial.Geometry.ClearPath
      curve.polynomial ambient middle finish}
    {owner : Owner (curve.polynomial.eval start)}
    (first : PreparedPath left owner) (second : PreparedPath right (finishOwner first)) :
    (Basic.PathModel.mk (certify curve differential sheet (append first second)).cells).integralSample =
      (Basic.PathModel.mk (certify curve differential sheet first).cells).integralSample +
      (Basic.PathModel.mk (certify curve differential sheet second).cells).integralSample := by
  rw [append_certify_cells]
  exact Basic.PathModel.integralSample_mk_append _ _

end Purelib.Curves.Hyperelliptic.Paths.PreparedPathGluing
