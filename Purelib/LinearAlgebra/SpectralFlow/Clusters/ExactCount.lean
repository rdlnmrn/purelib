module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.FactorWinding
import Purelib.RootIsolation.Exact.Divisibility
import Purelib.Polynomial.Winding.Box.Affine.Outside
import Purelib.Polynomial.Winding.Box.Product
import Purelib.Polynomial.Winding.Box.Constant
import Purelib.Polynomial.Clearance.Box.Boundary.Constant
import Purelib.Polynomial.Clearance.Box.Boundary.Translated
import Purelib.Polynomial.Dense.Gaussian.Roots.Linear.Evaluation
import Purelib.Geometry.Rational.Box.Outside
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Nat.Division
import Purelib.Tactic.Ring

/-! Exact characteristic root counts in rational rectangles with certified clear boundaries. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece)
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
open Purelib.RootIsolation
open Purelib.Polynomial
open Clearance.Box.Boundary.Basic (BoundaryClearance)
open Winding.Box.Basic (quadrupledBoxWinding)

/-- A displayed exact linear root inside the rectangle contributes one turn. -/
theorem linearWinding_inside {p : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    (root : Dense.Gaussian.Roots.Certificate.ExactRoot p) (degree : p.natDegree = 1)
    {target : Box} (inside : target.StrictContains root.point) :
    quadrupledBoxWinding p target = 4 := by
  let data := Dense.Gaussian.Roots.Linear.rootData degree
  have same := data.point_eq_of_root root.point root.root
  rw [same] at inside
  obtain ⟨left, right, below, above⟩ := inside
  have proper : target.Proper := ⟨left.trans right, below.trans above⟩
  let constant := Clearance.Box.Boundary.Constant.gaussianConstant_boundaryClearance data.leadingNonzero target
  let translated := Clearance.Box.Boundary.Translated.Affine.translatedCoordinate_boundaryClearanceBox
    data.point left right below above
  have winding := Winding.Box.Product.quadrupledBoxWinding_of_productIdentity target proper
    data.factorization constant translated
  rw [Winding.Box.Constant.quadrupledBoxWinding_gaussianConstant data.leadingNonzero target,
    Winding.Box.Affine.quadrupledBoxWinding_translatedCoordinate data.point left right below above,
    Int.zero_add] at winding
  exact winding

/-- The displayed factor has a nonnegative integral winding on a clear rectangle. -/
theorem factorWinding_integral (factor : FTA.Multiplicity.Basic.BoxFactor)
    (target : Box) (proper : target.Proper) (clearance : BoundaryClearance factor.entry.part.polynomial target) :
    ∃ count : Nat, quadrupledBoxWinding factor.entry.part.polynomial target = 4 * (count : Int) := by
  cases factor.result with
  | linear root degree =>
    by_cases contained : target.Contains root.point
    · cases (Box.Boundary.strict_or_boundary target _).mp contained with
      | inl inside => exact ⟨1, linearWinding_inside root degree inside⟩
      | inr boundary => exact (clearance.eval_ne_zero boundary root.root).elim
    · let data := Dense.Gaussian.Roots.Linear.rootData degree
      have same := data.point_eq_of_root root.point root.root
      have outside := Box.outsideSide contained
      rw [same] at outside
      exact ⟨0, Winding.Box.Affine.Outside.quadrupledBoxWinding_linear_of_outside data proper outside⟩
  | higher boxes degree =>
    let region : Clearance.Box.Region.ClearRegion factor.entry.part.polynomial target :=
      ⟨target, Box.refines_refl target, proper, clearance⟩
    exact ⟨Exact.Divisibility.regionCount region,
      Exact.Divisibility.regionCount_spec degree factor.entry.part.squarefree
        (boxes.elimination (Nat.lt_of_lt_of_le Nat.zero_lt_two degree)) region⟩

/-- The winding of a clear characteristic cut is four times a nonnegative count with multiplicities. -/
theorem boxSpectrum_winding_integral {n : Nat} (piece : RawPiece n) (t : Rational)
    (target : Box) (proper : target.Proper)
    (clearance : BoundaryClearance (atParameter piece.entries ⟨t, 0⟩) target) :
    ∃ count : Nat, quadrupledBoxWinding (atParameter piece.entries ⟨t, 0⟩) target = 4 * (count : Int) := by
  let spectrum := BoxSpectrum.prepare piece t
  have shape := isolate_shape piece.entries ⟨t, 0⟩
  rw [← spectrum.result_eq] at shape
  cases observed : spectrum.result with
  | zero _ =>
    rw [observed] at shape
    exact shape.elim
  | constant nonzero degree =>
    exact ⟨0, quadrupledBoxWinding_of_degree_zero nonzero degree target⟩
  | positive preprocessing factors nonempty pairwise =>
    have winding := spectrumPositiveWinding spectrum preprocessing factors nonempty pairwise observed target proper
      clearance
    have counted (index : Fin factors.length) : ∃ count : Nat,
        quadrupledBoxWinding (factors.get index).entry.part.polynomial target = 4 * (count : Int) :=
      factorWinding_integral _ target proper
        (spectrumFactorClearance spectrum preprocessing factors nonempty pairwise observed clearance index)
    let indices := List.ofFn (fun index : Fin factors.length => index)
    have sum (remaining : List (Fin factors.length)) : ∃ count : Nat,
        factorWindingSum (remaining.map fun index => (factors.get index).entry) target = 4 * (count : Int) := by
      induction remaining with
      | nil => exact ⟨0, rfl⟩
      | cons index remaining next =>
        obtain ⟨head, headEq⟩ := counted index
        obtain ⟨tail, tailEq⟩ := next
        refine ⟨(factors.get index).entry.multiplicity * head + tail, ?_⟩
        change ((factors.get index).entry.multiplicity : Int) *
          quadrupledBoxWinding (factors.get index).entry.part.polynomial target +
          factorWindingSum (remaining.map fun index => (factors.get index).entry) target = _
        rw [headEq, tailEq, Int.natCast_add, Int.natCast_mul]
        ring1
    obtain ⟨total, totalEq⟩ := sum indices
    have entries : (indices.map fun index => (factors.get index).entry) =
        factors.map fun factor => factor.entry := by
      unfold indices
      rw [Purelib.Data.List.OfFn.Basic.map_ofFn]
      exact Purelib.Data.List.OfFn.Basic.ofFn_map_cast factors rfl (fun factor => factor.entry)
    rw [entries] at totalEq
    exact ⟨total, winding.trans totalEq⟩

/-- Count the roots of the original exact spectrum in a clear rectangle, including multiplicities. -/
def countBoxSpectrum {n : Nat} (piece : RawPiece n) (t : Rational)
    (target : Box) (proper : target.Proper)
    (clearance : BoundaryClearance (atParameter piece.entries ⟨t, 0⟩) target) :
    {count : Nat // quadrupledBoxWinding (atParameter piece.entries ⟨t, 0⟩) target = 4 * (count : Int)} := by
  let raw := quadrupledBoxWinding (atParameter piece.entries ⟨t, 0⟩) target
  refine ⟨raw.toNat / 4, ?_⟩
  obtain ⟨count, counted⟩ := boxSpectrum_winding_integral piece t target proper clearance
  change raw = 4 * ((raw.toNat / 4 : Nat) : Int)
  have read : raw.toNat / 4 = count := by
    change raw = 4 * (count : Int) at counted
    rw [counted]
    change (4 * count) / 4 = count
    exact Purelib.Data.Nat.Division.mul_div_cancel_left count (Nat.zero_lt_succ 3)
  rw [read]
  exact counted

end Purelib.LinearAlgebra.SpectralFlow.Clusters

end
