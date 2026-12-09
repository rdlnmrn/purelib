module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.Simplex
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Dependent.Parallel

/-!
# Simplex refinement of an original rational section volume

Each original leaf and tetrahedron retains its single optional
coefficient attempt. Successful refinements project to the ordinary
section volume and share its verification and location APIs.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open TetrahedronInspection (Inspection)

variable {equation : Sparse Rational 3} {box : Box} {partition : box.Partition}

set_option genInjectivity false in
/-- The retained simplex preparation and selected inspection at each original tetrahedron. -/
public structure Simplex (original : SectionVolume equation partition) (budget : Nat) where
  /-- One refinement per original tetrahedron, indexed by the original inspection. -/
  attempts : DependentVector (fun leaf : Fin partition.leaves.length =>
    DependentVector (fun index : Fin 6 => Inspection.Simplex ((original.get leaf).get index) budget))
  /-- The selected original tetrahedron inspections in their original order. -/
  sections : SectionVolume equation partition
  /-- Each selected inspection uses the exact retained refinement for that original tetrahedron. -/
  sections_get : ∀ leaf index, ((sections.get leaf).get index) = ((attempts.get leaf).get index).result

/-- Refine the necessary original face enclosures with one coefficient calculation per tetrahedron.

The supplied section volume provides all vertex and directional caches.
The common budget bounds raw coefficients separately for each refinement.
-/
public def refineWithSimplex (original : SectionVolume equation partition) (budget : Nat) :
    Simplex original budget := by
  let attempts := DependentVector.ofFnParallelWith 8 fun leaf : Fin partition.leaves.length =>
    DependentVector.ofFn fun index : Fin 6 => ((original.get leaf).get index).refineWithSimplex budget
  let sections := DependentVector.ofFn fun leaf : Fin partition.leaves.length =>
    DependentVector.ofFn fun index : Fin 6 => ((attempts.get leaf).get index).result
  refine ⟨attempts, sections, ?_⟩
  intro leaf index
  dsimp only [sections]
  rw [DependentVector.ofFn_get, DependentVector.ofFn_get]

namespace Simplex

/-- The common budget pays the preflights of all retained refinements on the original tetrahedra. -/
public theorem withinCapacity {original : SectionVolume equation partition} {budget : Nat}
    (refinement : Simplex original budget) (enough : FaceValueRange.Simplex.contributionCount equation ≤ budget) :
    ∀ leaf index, ((refinement.attempts.get leaf).get index).WithinCapacity :=
  fun leaf index => ((refinement.attempts.get leaf).get index).withinCapacity enough

/-- An originally resolved leaf remains resolved after coefficient refinement. -/
public theorem resolved_of_original {original : SectionVolume equation partition} {budget : Nat}
    (refinement : Simplex original budget) (leaf : Fin partition.leaves.length)
    (ready : original.LeafResolved leaf) : refinement.sections.LeafResolved leaf := by
  intro index
  rw [refinement.sections_get, ((refinement.attempts.get leaf).get index).result_eq_of_resolved (ready index)]
  exact ready index

/-- Each final tetrahedron has the exact vertex observations of the supplied section volume. -/
public theorem readings {original : SectionVolume equation partition} {budget : Nat}
    (refinement : Simplex original budget) (leaf : Fin partition.leaves.length) (index : Fin 6) :
    ((refinement.sections.get leaf).get index).readings = ((original.get leaf).get index).readings :=
  (congrArg Inspection.readings (refinement.sections_get leaf index)).trans
    (((refinement.attempts.get leaf).get index).result_readings)

end Simplex
end Purelib.Geometry.Surfaces.Implicit.SectionVolume
