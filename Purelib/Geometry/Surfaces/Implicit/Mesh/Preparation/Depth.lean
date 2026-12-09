module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Preparation
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Perturbation.Depth
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.FaceValueRange.SparseQuadratic
import Purelib.Data.Nat.Order
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Geometric.QuarterRadius

/-! # A sufficient depth for the actual generated implicit section preparation -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput

open Purelib.Data.Rat
open Fraction (Rational)
open Geometric.QuarterRadius
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Data.Nat

open Purelib.Approximation.Rational.Geometric in
/-- Choose a complete subdivision depth beyond which the production perturbation lies in the unit scale. -/
public def perturbationUnitDepth (box : Box) : Nat :=
  Search.firstQuarterBelow (shortestWidth box ^ 2) 0 1

open Fraction.Order Purelib.Approximation.Rational.Geometric in
/-- At any depth beyond its scale cutoff, the actual production tolerance is at most one. -/
public theorem perturbationTolerance_le_one (box : Box) {depth : Nat} (enough : perturbationUnitDepth box ≤ depth) :
    perturbationTolerance box depth ≤ 1 := by
  let scale := shortestWidth box ^ 2
  have nonnegative : 0 ≤ scale := Arithmetic.sq_nonneg_direct _
  have paid := (quarterRadius_antitone nonnegative enough).trans
    (Search.firstQuarterBelow_accurate scale nonnegative 0 1 (by decide +kernel)).le
  apply (perturbationTolerance_le_shortest box depth).trans
  apply Arithmetic.nonnegative_le_of_sq_le_sq (by decide +kernel : (0 : Rational) ≤ 1)
  rw [Fraction.Field.mul_pow_direct, Dyadic.half_pow_sq, show (1 : Rational) ^ 2 = 1 by decide +kernel]
  rw [quarterRadius_eq_mul_pow, mul_comm] at paid
  exact paid

/-- The common depth for the original enclosure, variation and perturbation-scale requests. -/
private def marginDepth (box : Box) (equation : Sparse Rational 3)
    (boundary regularity vertex : Rational) : Nat :=
  max (BoundaryPartition.sufficientDepth equation box boundary)
    (max (VolumeInspection.sufficientDepth equation box regularity)
      (max (SectionVolume.sufficientDepth equation box vertex) (perturbationUnitDepth box)))

/-- Select the number of complete production rounds for the supplied margins.

The maximum pays the boundary enclosure, the original equation and
derivative tests, the tetrahedral variation, and the perturbation scale.
One extra round accommodates the movement of the original grid knots.
-/
public def geometryDepthFor (box : Box) (equation : Sparse Rational 3)
    (boundary regularity vertex : Rational) : Nat :=
  marginDepth box equation boundary regularity vertex + 1

/-- At the selected depth or later, the actual preparation reaches a grid with all local tests paid.

The original pointwise boundary and regularity hypotheses give the
boundary exclusion and resolved value-or-derivative tests. The ordinary
tetrahedral tests are also resolved if the exact moved vertex cache
meets the supplied positive vertex margin. The statement retains the
actual production outcome, including its independent pair checks.
-/
public theorem prepareGeometry_resolves_of_margins (box : Box) (equation : Sparse Rational 3)
    (proper : box.Proper) {boundary regularity vertex : Rational}
    (boundaryPositive : 0 < boundary) (regularityPositive : 0 < regularity) (vertexPositive : 0 < vertex)
    (boundaryMargin : ∀ (direction : Fin 3) (upper : Bool) (point : Fin 3 → Rational),
      (box.face direction upper).Contains point → boundary ≤ ratAbs (equation.eval point))
    (separated : ∀ point : Fin 3 → Rational, box.Contains point →
      regularity ≤ ratAbs (equation.eval point) ∨
        ∃ axis : Fin 3, regularity ≤ ratAbs ((equation.coordinateDerivative axis).eval point))
    {depth : Nat} (enough : geometryDepthFor box equation boundary regularity vertex ≤ depth)
    (simplexBudget : Option Nat := none) :
    match prepareGeometry box equation depth simplexBudget with
    | .sections _ _ grid _ =>
      (∀ leaf, ((VolumeInspection.inspect equation grid.moved.partition).get leaf).Resolved) ∧
      (vertex ≤ grid.vertexMargin →
        ∀ leaf, (grid.samples.inspectSections (FaceValueRange.automatic equation)).LeafResolved leaf)
    | _ => False := by
  cases depth with
  | zero => exact (Nat.not_succ_le_zero _ enough).elim
  | succ d =>
    have later : marginDepth box equation boundary regularity vertex ≤ d := Nat.le_of_succ_le_succ enough
    have boundaryDepth : BoundaryPartition.sufficientDepth equation box boundary ≤ d :=
      (Order.le_max_left _ _).trans later
    have outer (degree : Nat) :
        degree ≤ max (SectionVolume.sufficientDepth equation box vertex) (perturbationUnitDepth box) →
          degree ≤ d := fun order => order.trans ((Order.le_max_right _ _).trans ((Order.le_max_right _ _).trans later))
    have regularityDepth : VolumeInspection.sufficientDepth equation box regularity ≤ d :=
      (Order.le_max_left _ _).trans ((Order.le_max_right _ _).trans later)
    have triangleDepth : SectionVolume.sufficientDepth equation box vertex ≤ d := outer _ (Order.le_max_left _ _)
    have unitDepth : perturbationUnitDepth box ≤ d := outer _ (Order.le_max_right _ _)
    have boundaryReady := BoundaryInspection.inspect_ready_of_margin equation box boundaryPositive
      boundaryMargin (boundaryDepth.trans (Nat.le_succ d))
    have reached := prepareGeometry_reachesSections box equation (d + 1) proper boundaryReady simplexBudget
    have unit := perturbationTolerance_le_one box (unitDepth.trans (Nat.le_succ d))
    have tolerances := perturbationTolerance_le_width box (d + 1)
    generalize actual_eq : prepareGeometry box equation (d + 1) simplexBudget = actual
    rw [actual_eq] at reached
    cases actual with
    | degenerate _ _ => exact reached
    | boundary _ _ _ _ _ => exact reached
    | sections _ _ grid _ =>
      exact ⟨grid.volume_resolved unit tolerances regularityPositive separated regularityDepth,
        fun observed => grid.sections_resolved_of_margin unit tolerances (FaceValueRange.automatic equation)
          vertexPositive observed triangleDepth⟩

/-- The same sufficient depth reaches the pair checks once the moved vertex bank pays its margin.

Boundary exclusion and the local geometric tests come from the supplied
pointwise margins. The last comparison uses the actual sampled vertex
margin. The independent intersection checks retain their original outcome.
-/
public theorem prepareGeometry_reachesIntersections_of_margins (box : Box) (equation : Sparse Rational 3)
    (proper : box.Proper) {boundary regularity vertex : Rational}
    (boundaryPositive : 0 < boundary) (regularityPositive : 0 < regularity) (vertexPositive : 0 < vertex)
    (boundaryMargin : ∀ (direction : Fin 3) (upper : Bool) (point : Fin 3 → Rational),
      (box.face direction upper).Contains point → boundary ≤ ratAbs (equation.eval point))
    (separated : ∀ point : Fin 3 → Rational, box.Contains point →
      regularity ≤ ratAbs (equation.eval point) ∨
        ∃ axis : Fin 3, regularity ≤ ratAbs ((equation.coordinateDerivative axis).eval point))
    {depth : Nat} (enough : geometryDepthFor box equation boundary regularity vertex ≤ depth)
    (simplexBudget : Option Nat := none) :
    match prepareGeometry box equation depth simplexBudget with
    | .sections _ _ grid outcome =>
      (∀ leaf, ((VolumeInspection.inspect equation grid.moved.partition).get leaf).Resolved) ∧
      (vertex ≤ grid.vertexMargin → outcome.ReachedIntersections)
    | _ => False := by
  have resolved := prepareGeometry_resolves_of_margins box equation proper boundaryPositive regularityPositive
    vertexPositive boundaryMargin separated enough simplexBudget
  have reached := prepareGeometry_reachesIntersections_of_sectionsResolved box equation depth simplexBudget
  generalize actual_eq : prepareGeometry box equation depth simplexBudget = actual
  rw [actual_eq] at resolved reached
  cases actual with
  | degenerate _ _ => exact resolved
  | boundary _ _ _ _ => exact resolved
  | sections _ _ _ _ => exact ⟨resolved.1, fun observed => reached (resolved.2 observed)⟩

/-- The selected depth prepares the original implicit section if its moved vertex readings pay their margin.

The actual run first checks the boundary and local sections. The
generated grid then supplies its own complete intersection evidence.
The remaining premise concerns the original moved vertex cache at the
chosen depth and does not require a supplied triangulation or pair bank.
-/
public theorem prepareGeometry_prepared_of_margins (box : Box) (equation : Sparse Rational 3)
    (proper : box.Proper) {boundary regularity vertex : Rational}
    (boundaryPositive : 0 < boundary) (regularityPositive : 0 < regularity) (vertexPositive : 0 < vertex)
    (boundaryMargin : ∀ (direction : Fin 3) (upper : Bool) (point : Fin 3 → Rational),
      (box.face direction upper).Contains point → boundary ≤ ratAbs (equation.eval point))
    (separated : ∀ point : Fin 3 → Rational, box.Contains point →
      regularity ≤ ratAbs (equation.eval point) ∨
        ∃ axis : Fin 3, regularity ≤ ratAbs ((equation.coordinateDerivative axis).eval point))
    {depth : Nat} (enough : geometryDepthFor box equation boundary regularity vertex ≤ depth)
    (simplexBudget : Option Nat := none) :
    match prepareGeometry box equation depth simplexBudget with
    | .sections _ _ grid outcome => vertex ≤ grid.vertexMargin → ∃ saved, outcome = .prepared saved
    | _ => False := by
  have reached := prepareGeometry_reachesIntersections_of_margins box equation proper boundaryPositive
    regularityPositive vertexPositive boundaryMargin separated enough simplexBudget
  have prepared := prepareGeometry_prepared_of_reachedIntersections box equation depth simplexBudget
  generalize prepareGeometry box equation depth simplexBudget = attempted at reached prepared ⊢
  cases attempted with
  | degenerate => exact reached
  | boundary => exact reached
  | sections _ _ _ _ => exact fun observed => prepared (reached.2 observed)

end Purelib.Geometry.Surfaces.Implicit.SectionInput
