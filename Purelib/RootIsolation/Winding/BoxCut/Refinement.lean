module

public import Purelib.RootIsolation.Winding.BoxCut.Basic
public import Purelib.Geometry.Rational.Box.Dimensions
public import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Rational.Box.Neighborhood
import Purelib.RootIsolation.Subdivision.Raw.Grid.Elimination
import Purelib.RootIsolation.Subdivision.Raw.Selection
import Purelib.RootIsolation.Exact.PolynomialCount
import Purelib.Polynomial.Elimination.Axis.Separated
import Purelib.Polynomial.Winding.Box.Subdivision
import Purelib.Data.Rat.Geometric.Depth
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-! Finite rational subdivision of singleton boxes with preservation of the original polynomial's winding. -/

public section

namespace Purelib.RootIsolation.Winding.BoxCut.SingletonBox

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Winding.Box.Basic (quadrupledBoxWinding)
open Elimination.Axis.Certificate.AxisSafeCuts (AxisEliminationCertificate)
open Subdivision.Raw.Grid.Elimination (safeRawFourGrid)
open Subdivision.Raw.Selection (firstNonzeroChild firstNonzeroChild_rawWinding_ne)
open Owner.Local.Basic (LocalOwner)

set_option genInjectivity false in
/-- A nested local owner of the same radical, preserving the original polynomial's complete winding.

A size predicate specifies independent side-length bounds for the returned rectangle. -/
structure Refinement (b : SingletonBox) (size : Box → Prop) where
  /-- Winding-one child of the unchanged squarefree representative. -/
  owner : LocalOwner b.squarefree
  /-- Both coordinate intervals lie in the input rectangle. -/
  nested : owner.box.Refines b.box
  /-- Original polynomial winding is unchanged, including all repetitions. -/
  winding_eq : quadrupledBoxWinding b.poly owner.box = quadrupledBoxWinding b.poly b.box
  /-- The returned rectangle meets the requested size. -/
  sized : size owner.box

constructive_injectivity Refinement

/-- Reuse the original polynomial and radical with the certified child rectangle. -/
@[expose] def Refinement.refined {b : SingletonBox} {size : Box → Prop} (r : Refinement b size) : SingletonBox :=
  ⟨b.poly, b.radical, r.owner⟩

/-- Refinement preserves exact algebraic multiplicity. -/
theorem Refinement.multiplicity_eq {b : SingletonBox} {size : Box → Prop} (r : Refinement b size) :
    r.refined.multiplicity = b.multiplicity := by
  have h := r.refined.multiplicity_spec.2.symm.trans (r.winding_eq.trans b.multiplicity_spec.2)
  omega0

private def elimination (b : SingletonBox) :=
  Elimination.Axis.Separated.separatedAxisEliminationCertificate b.squarefree b.squarefree_nonzero
    b.squarefree_degree_pos

private theorem unique_readings {α : Type} (r t : α → Int) (a b c d : α) (total : Int)
    (count : ∀ x, ∃ n : Nat, r x = 4 * (n : Int)) (empty : ∀ x, r x = 0 → t x = 0)
    (one : r a + r b + r c + r d = 4) (sum : t a + t b + t c + t d = total) (nz : r a ≠ 0) :
    r a = 4 ∧ t a = total := by
  obtain ⟨na, ha⟩ := count a
  obtain ⟨nb, hb⟩ := count b
  obtain ⟨nc, hc⟩ := count c
  obtain ⟨nd, hd⟩ := count d
  have zb := empty b (by omega0)
  have zc := empty c (by omega0)
  have zd := empty d (by omega0)
  exact ⟨by omega0, by omega0⟩

private def central (b : SingletonBox) {degree : Nat} (elim : AxisEliminationCertificate b.squarefree degree) :
    Refinement b (fun q => q.widthX ≤ (2 / 3 : Rational) * b.box.widthX ∧
      q.widthY ≤ (2 / 3 : Rational) * b.box.widthY) := by
  let state : State.Raw.RawWindingState b.squarefree b.box :=
    ⟨b.box, Box.refines_refl _, b.proper, b.owner.clearance, b.winding_ne_zero⟩
  let grid := safeRawFourGrid elim state
  let child := firstNonzeroChild grid
  let raw := fun (c : Clearance.Box.Refinement.Contracting.RawChild b.squarefree b.box state.box) =>
    quadrupledBoxWinding b.squarefree c.box
  let weight := fun (c : Clearance.Box.Refinement.Contracting.RawChild b.squarefree b.box state.box) =>
    quadrupledBoxWinding b.poly c.box
  have count (c) : ∃ n : Nat, raw c = 4 * (n : Int) :=
    ⟨_, Exact.winding_eq_four_mul_count _ c.proper c.clearance⟩
  have empty (c) : raw c = 0 → weight c = 0 := winding_zero_of_radical b.radical c.proper c.clearance
  have total : raw grid.lowerLeft + raw grid.upperLeft + raw grid.lowerRight + raw grid.upperRight = 4 :=
    grid.additive.symm.trans b.singleton
  let cuts := Clearance.Box.Grid.Four.Elimination.buildClearFourGrid elim state.box state.proper
  have mass : weight grid.lowerLeft + weight grid.upperLeft + weight grid.lowerRight + weight grid.upperRight =
      quadrupledBoxWinding b.poly b.box :=
    (Purelib.Polynomial.Winding.Box.Subdivision.quadrupledBoxWinding_four_split b.poly b.box cuts.xCut cuts.yCut
      cuts.xInside cuts.yInside).symm
  have nz : raw child ≠ 0 := firstNonzeroChild_rawWinding_ne grid
  have hx := Elimination.Axis.Cuts.verticalSafeCoordinate_contraction elim state.box state.proper
  have hy := Elimination.Axis.Cuts.horizontalSafeCoordinate_contraction elim state.box state.proper
  have which : child = grid.lowerLeft ∨ child = grid.upperLeft ∨ child = grid.lowerRight ∨ child = grid.upperRight := by
    unfold child firstNonzeroChild
    split
    · exact Or.inl rfl
    split
    · exact Or.inr (Or.inl rfl)
    split
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have chosen : (raw child = 4 ∧ weight child = quadrupledBoxWinding b.poly b.box) ∧
      child.box.widthX ≤ (2 / 3 : Rational) * b.box.widthX ∧ child.box.widthY ≤ (2 / 3 : Rational) * b.box.widthY := by
    rcases which with h | h | h | h
    all_goals rw [h] at nz ⊢
    · exact ⟨unique_readings raw weight _ _ _ _ _ count empty total mass nz, hx.1.le, hy.1.le⟩
    · exact ⟨unique_readings raw weight _ grid.lowerLeft grid.lowerRight grid.upperRight _ count empty
        (by omega0) (by omega0) nz, hx.1.le, hy.2.le⟩
    · exact ⟨unique_readings raw weight _ grid.lowerLeft grid.upperLeft grid.upperRight _ count empty
        (by omega0) (by omega0) nz, hx.2.le, hy.1.le⟩
    · exact ⟨unique_readings raw weight _ grid.lowerLeft grid.upperLeft grid.lowerRight _ count empty
        (by omega0) (by omega0) nz, hx.2.le, hy.2.le⟩
  exact ⟨⟨child.box, child.proper, child.clearance, chosen.1.1⟩, child.refinesParent, chosen.1.2, chosen.2⟩

private theorem two_steps {x y z : Rational} (nn : 0 ≤ x) (first : y ≤ (2 / 3 : Rational) * x)
    (second : z ≤ (2 / 3 : Rational) * y) : z ≤ x / 2 := by
  have bound := second.trans (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct first (by decide))
  rw [← mul_assoc] at bound
  change z ≤ x * (2 : Rational)⁻¹
  rw [mul_comm x]
  exact bound.trans (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide) nn)

/-- Two central safe subdivisions halve both side lengths, including when the geometric midpoint is a root. -/
private def halve (b : SingletonBox) :
    Refinement b (fun q => q.widthX ≤ b.box.widthX / 2 ∧ q.widthY ≤ b.box.widthY / 2) := by
  let elim := elimination b
  let first := central b elim
  let second := central first.refined elim
  exact ⟨second.owner, second.nested.trans first.nested, second.winding_eq.trans first.winding_eq,
    two_steps b.box.widthX_nonneg first.sized.1 second.sized.1,
    two_steps b.box.widthY_nonneg first.sized.2 second.sized.2⟩

set_option genInjectivity false in
/-- An exact Gaussian root at the midpoint or a nested rectangle with both side lengths at most halved. -/
inductive RefineStep (b : SingletonBox) where
  /-- The point lies strictly inside the original box and vanishes on the original polynomial. -/
  | exact (point : Purelib.Data.Gaussian.Basic.Canonical) (inside : b.box.StrictContains point)
      (zero : b.poly.eval point = 0)
  /-- A smaller winding-one box retains the same original polynomial, radical, and multiplicity. -/
  | narrowed (child : Refinement b (fun q => q.widthX ≤ b.box.widthX / 2 ∧ q.widthY ≤ b.box.widthY / 2))

constructive_injectivity RefineStep

/-- Check the exact midpoint first, then use safe lines to shrink each side by at least a factor of two. -/
def quadrisect (b : SingletonBox) : RefineStep b :=
  if h : b.poly.eval b.box.midpoint = 0 then
    .exact b.box.midpoint (Box.midpoint_strictContains b.proper) h
  else .narrowed (halve b)

private def refineDepth (ε : Rational) {degree : Nat} : (n : Nat) → (b : SingletonBox) →
    AxisEliminationCertificate b.squarefree degree →
    (2 / 3 : Rational) ^ n * b.box.widthX < ε → (2 / 3 : Rational) ^ n * b.box.widthY < ε →
    Refinement b (fun q => q.widthX < ε ∧ q.widthY < ε)
  | 0, b, _, x, y =>
    ⟨b.owner, Box.refines_refl _, rfl, by rwa [pow_zero, one_mul] at x, by rwa [pow_zero, one_mul] at y⟩
  | n + 1, b, elim, x, y => by
    let child := central b elim
    let last := refineDepth ε n child.refined elim
      ((Geometric.Depth.contracted_width_le (by decide) n child.sized.1).trans_lt x)
      ((Geometric.Depth.contracted_width_le (by decide) n child.sized.2).trans_lt y)
    exact ⟨last.owner, last.nested.trans child.nested, last.winding_eq.trans child.winding_eq, last.sized⟩

/-- Refine both coordinates strictly below any positive rational tolerance with one retained pair of eliminants. -/
def refineTo (b : SingletonBox) {ε : Rational} (positive : 0 < ε) :
    Refinement b (fun q => q.widthX < ε ∧ q.widthY < ε) := by
  let width := max b.box.widthX b.box.widthY
  let depth := Geometric.Depth.geometricDepth width (ε / 2)
  have x := Fraction.Order.Basic.le_max_left b.box.widthX b.box.widthY
  have y := Fraction.Order.Basic.le_max_right b.box.widthX b.box.widthY
  have narrow := (Geometric.Depth.geometricDepth_sufficient (b.box.widthX_nonneg.trans x)
    (Fraction.Order.Field.div_pos_direct positive (by decide))).trans_lt (Fraction.Order.Field.half_lt_self positive)
  have nn := Fraction.Order.Arithmetic.pow_nonneg_direct (by decide : (0 : Rational) ≤ 2 / 3) depth
  exact refineDepth ε depth b (elimination b)
    ((Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct x nn).trans_lt narrow)
    ((Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct y nn).trans_lt narrow)

end Purelib.RootIsolation.Winding.BoxCut.SingletonBox

end
