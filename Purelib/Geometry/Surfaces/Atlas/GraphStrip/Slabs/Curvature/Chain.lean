module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs
public import Purelib.Geometry.Rational.Box.Polynomial.Integral
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Geometry.Rational.Box.Polynomial.Green.Subdivision.VerticalChain
import Purelib.Integration.CertifiedProgram.Comparison
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Approximation.Matrix.Operational.Named

/-! # Aggregate curvature on the original checked graph slab chain -/

public section

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs

open Purelib.Approximation.Matrix.Operational

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data.List
open Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Integration.CertifiedProgram.Program (output_equivalent_geometric)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Polynomial.Multivariate (Sparse)

variable {strip : GraphStrip} {cuts : List Rational}

/-- The actual generated slab programs retain an ordered fold and comparison to the uncut area program.

The only numerical hypotheses identify the original programs' per-stage
samples with Green boundaries using the same displayed coefficients.
The exact vertical chain cancels interior connection seams and concatenates
the original graph edges. The fold consumes the original child outputs and
their exact cached sampling views.
-/
def compareChainArea (slabs : Slabs strip cuts) {horizontal vertical : Nat → Sparse Rational 2}
    (parentFamily : Family (box := strip.box) horizontal vertical)
    (childFamily : ∀ cell : slabs.Cell, Family (box := (slabs.stripAt cell).box) horizontal vertical)
    (parent : CachedProgram) (children : slabs.Cell → CachedProgram)
    (parentSamples : ∀ stage, parent.geometric.sample stage = (parentFamily stage).integral)
    (childSamples : ∀ cell stage, (children cell).geometric.sample stage = (childFamily cell stage).integral) :
    (fold : Sum.ObservedFold (fun cell => (children cell).output) (fun cell => (children cell).geometric) slabs.word) ×
      NamedEquivalent fold.value.name parent.output.name := by
  let fold := Sum.observedFold (fun cell => (children cell).output) (fun cell => (children cell).geometric)
    (fun cell => output_equivalent_geometric (children cell)) slabs.word
  have samples (stage : Nat) : parent.geometric.sample stage = fold.geometric.sample stage := by
    rw [parentSamples, fold.geometric_eq, Sum.geometricList_sample, Map.map_map, word, OfFn.Basic.map_ofFn]
    change _ = gaussianSum (List.ofFn fun cell => (children cell).geometric.sample stage)
    have same := OfFn.Basic.ofFn_congr (fun cell => childSamples cell stage)
    rw [same]
    exact (parentFamily stage).integral_verticalChain slabs.chain
      (fun cell => (slabs.stripAt cell).box) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun cell => childFamily cell stage)
  let equivalent : NamedEquivalent (Named.geometricNamed parent.geometric).name
      (Named.geometricNamed fold.geometric).name :=
    Sequence.Name.Equivalence.approximationEquivalent_toNamed
      (Sequence.Equivalence.approximationEquivalentOfSamplesEq
        parent.geometric.toApproximation fold.geometric.toApproximation samples)
  exact ⟨fold, fold.relation.trans (equivalent.symm.trans (output_equivalent_geometric parent).symm)⟩

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs
