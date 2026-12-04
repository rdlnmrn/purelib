module

public import Purelib.Geometry.Surfaces.Atlas.Refinement.CutTree.Period
public import Purelib.Geometry.Surfaces.Atlas.Refinement.CutTree.Turning
import Purelib.Geometry.Surfaces.Atlas.Refinement.CutTree.Topology
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence

/-! # Original physical source comparisons on one conforming cut tree -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.Integrates.CutTree.Conforming

open Purelib.Approximation.Gaussian.Division.Prepared (Quotient)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon.Stokes (Triangulation)
open Purelib.Topology.Surface.Triangulation

/-- The same conforming cut tree preserves its original normalized area and exterior connection and its Euler count.

Both native quotients retain their prepared denominators. Their two
refined numerators read actual bounded terminal programs in order. The
Euler equality follows from the checked incidence of that same cut tree.
-/
public def compareInPeriod {source : Canonical → Rational} {box : Box} {parent : CachedProgram}
    {tree : CutTree source box parent} {vertices faces : Nat} {owner : Triangulation vertices faces}
    {banks : FourBanks box owner} (checked : Conforming source tree owner banks)
    {period exteriorOutput : CoherentNamed} (nativeArea : Quotient parent.output.neg period)
    {horizontal vertical : Sparse Rational 2}
    (boundaries : (nativeBox : Box) → PolynomialBoundary nativeBox horizontal vertical)
    (nativeExterior : Quotient exteriorOutput period)
    (exteriorOriginal : exteriorOutput = RefinementProgram.outputSum ([0, 1, 2, 3].map (boundaries box).sideProgram)) :
    (area : type_of% (tree.compareLeafFoldInPeriod parent.output parent.output.neg rfl rfl nativeArea)) ×
      (exterior : type_of% (tree.compareExteriorInPeriod boundaries nativeExterior exteriorOriginal)) ×
      {_combined : NamedEquivalent (nativeArea.output.add nativeExterior.output).name
          (area.2.1.output.add exterior.2.2.1.output).name //
        owner.eulerCharacteristic = Quadrilateral.disk.eulerCharacteristic} :=
  let area := tree.compareLeafFoldInPeriod parent.output parent.output.neg rfl rfl nativeArea
  let exterior := tree.compareExteriorInPeriod boundaries nativeExterior exteriorOriginal
  let combined := coherentAdd_respects _ _ _ _ area.2.2.val exterior.2.2.2.val
  ⟨area, exterior, combined, checked.euler.trans Quadrilateral.euler.symm⟩

/-- Read the area, exterior connection, exterior turns and Euler count of the same physical cut tree.

The area and connection retain their original prepared period. The turn
readbacks use the original chart and metric at every inherited corner and
inserted join. They cover both the bounded leaves of the exterior
connection word and all further vertices of the retained topology clock.
-/
public def compareInPeriodWithTurns {source : Canonical → Rational} {box : Box} {parent : CachedProgram}
    {tree : CutTree source box parent} {vertices faces : Nat} {owner : Triangulation vertices faces}
    {banks : FourBanks box owner} (checked : Conforming source tree owner banks)
    {period exteriorOutput : CoherentNamed} (nativeArea : Quotient parent.output.neg period)
    {horizontal vertical : Sparse Rational 2}
    (boundaries : (nativeBox : Box) → PolynomialBoundary nativeBox horizontal vertical)
    (nativeExterior : Quotient exteriorOutput period)
    (exteriorOriginal : exteriorOutput = RefinementProgram.outputSum ([0, 1, 2, 3].map (boundaries box).sideProgram))
    (proper : box.Proper) (leafProper : ∀ slot : Fin tree.leafCount, (tree.leafAt slot).1.Proper)
    {map : RationalMap} (expressions : RationalMap.Expressions map)
    (admitted : ∀ p : Canonical, box.Contains p → expressions.Admitted ⟨p.re, p.im⟩)
    (metric : Point Rational → Gram Rational)
    (positive : ∀ p : Canonical, box.Contains p → (metric (map.eval ⟨p.re, p.im⟩)).Positive) :
    {_comparison : type_of% (checked.compareInPeriod nativeArea boundaries nativeExterior exteriorOriginal) //
      tree.ExteriorTurns proper leafProper expressions admitted metric positive ∧
      ∀ (side : Fin 4) (index : Nat) (bound : index + 1 < (banks.side side).length),
        type_of% (banks.sideJoin_turn_zero proper side index bound expressions admitted metric positive)} :=
  ⟨checked.compareInPeriod nativeArea boundaries nativeExterior exteriorOriginal,
    tree.exteriorTurns proper leafProper expressions admitted metric positive,
    fun side index bound => banks.sideJoin_turn_zero proper side index bound expressions admitted metric positive⟩

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.Integrates.CutTree.Conforming
