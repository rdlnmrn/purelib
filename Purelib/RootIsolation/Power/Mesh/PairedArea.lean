module

public import Purelib.RootIsolation.Power.Mesh.EnergyLoss
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Approximation.Rational.Budget.Aggregate
import Purelib.Data.Gaussian.Norm.Sum.Indexed
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! # Paired area from the actual face count of a refined lifted cell -/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Approximation.Rational.Budget
open Purelib.Approximation.Rational.Geometric
open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Geometry.Grid.ClearGrid (Cell)
open Purelib.Polynomial.Clearance.Box.Region (RegionClearance)

/-- The fixed original cell scale for a cubic bound in each retained leaf's squared diameter.

The actual number of sheets and the original box diagonal determine the
count times diameter. Squaring this constant pays the two finite-sum
count factors, leaving one quarter-scale decay.
-/
public def pairedAreaScale (box : Box) (degree : Nat.Positive.RootDegree) (factor : Rational) : Rational :=
  factor * (Aggregate.countCoordinate (2 * degree.value) * box.diagonalSq) ^ 2 * box.diagonalSq

/-- Select one finite depth which bounds the leaf diameter and pays the complete paired-area target. -/
public def preparePairedAreaDepth (box : Box) (degree : Nat.Positive.RootDegree) (factor target : Rational)
    (floor : Nat) (positive : 0 < target) :
    Search.Selection (max box.diagonalSq (pairedAreaScale box degree factor)) floor (min 1 target) :=
  Search.Selection.build _ (box.diagonalSq_nonneg.trans (Basic.le_max_left _ _)) floor _
    (Basic.lt_min (by decide) positive)

/-- Any subsequent depth meets the original leaf unit cap and the whole-cell area budget. -/
public theorem pairedAreaDepth_paid {box : Box} {degree : Nat.Positive.RootDegree} {factor target : Rational}
    {floor depth : Nat}
    (selection : Search.Selection (max box.diagonalSq (pairedAreaScale box degree factor)) floor (min 1 target))
    (later : selection.stage ≤ depth) :
    quarterRadius box.diagonalSq depth ≤ 1 ∧
      quarterRadius (pairedAreaScale box degree factor) depth < target := by
  have paid := selection.later_accurate later
  have divide {first last : Rational} (bounded : first ≤ last) :
      quarterRadius first depth ≤ quarterRadius last depth :=
    Field.divide_mono bounded (Arithmetic.pow_pos_direct (by decide) depth)
  exact ⟨((divide (Basic.le_max_left _ _)).trans_lt paid).le.trans (Basic.min_le_left _ _),
    ((divide (Basic.le_max_right _ _)).trans_lt paid).trans_le (Basic.min_le_right _ _)⟩

variable {polynomial : CoefficientPolynomial} {ambient : Box} {cell : Cell polynomial ambient}
  {clearance : RegionClearance polynomial cell.box}
  {degree : Nat.Positive.RootDegree} {budget : Budget cell clearance degree}

/-- The original complete face sum keeps one quarter-scale factor after paying its actual count.

The terms are indexed by the unchanged lifted mesh faces. The cubic
pointwise bound cancels two diameter factors against the exact square
of the native face count.
-/
public theorem pairedAreaSum_le (mesh : Mesh budget) (areas : Fin mesh.triangles.length → Canonical)
    {factor : Rational}
    (bounded : ∀ index, normSq (areas index) ≤ factor * quarterRadius cell.box.diagonalSq budget.depth ^ 3) :
    normSq (sumFin areas) ≤ quarterRadius (pairedAreaScale cell.box degree factor) budget.depth := by
  let diameter := quarterRadius cell.box.diagonalSq budget.depth
  let count : Rational := mesh.triangles.length
  let total := Aggregate.countCoordinate (2 * degree.value) * cell.box.diagonalSq
  have countRead : count * diameter = total := by
    unfold total
    rw [Aggregate.countCoordinate_eq]
    exact mesh.triangleCount_mul_diameter
  calc
    _ ≤ count ^ 2 * (factor * diameter ^ 3) :=
      Gaussian.Norm.Sum.Indexed.normSq_sumFin_le areas _ bounded
    _ = factor * (count * diameter) ^ 2 * diameter := by ring1
    _ = diameter * (factor * total ^ 2) := by rw [countRead]; ring1
    _ = _ := by
      unfold diameter pairedAreaScale
      rw [quarterRadius_mul]
      exact congrArg (fun scale => quarterRadius scale budget.depth) (by unfold total; ring1)

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh
