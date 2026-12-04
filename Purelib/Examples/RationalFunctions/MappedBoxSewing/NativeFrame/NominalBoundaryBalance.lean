module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.NominalBoundarySources

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Perimeter
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.NominalBoundary

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.BoundaryWord

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeSourceSewing
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.ComponentSources
import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.NativeFrame
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Crossings

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.NormalizedOutput

import Purelib.Topology.Surface.Triangulation.Boundary.Components
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.Source
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Contraction
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression.Source.Path
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Topology.Surface.Triangulation.Boundary
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement.Source
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
public import Purelib.Examples.RationalFunctions.MappedBoxSewing
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.List.Path
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Surfaces.Triangulation.Face
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Data.Gaussian.Basic
public import Purelib.Approximation.Gaussian.Equivalence

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
namespace Jacobian.Boundary.SurfaceReference.NativeFrame.NominalBoundary

open Jacobian.Boundary.PhysicalSources
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Surfaces.Triangulation.Turning
open Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling (BoundaryCache)
open Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement renaming Sources → RefinementSources
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Traces.Sources.Chords
open Purelib.Data.Gaussian.Basic (Canonical)

/-- The original paired output reads the exact two retained complete source observations. -/
private theorem paired_output : paired.output =
    CoherentNamed.add sourceObserved.2.2.output (CoherentNamed.neg developedObserved.output) := by
  have retained (actual : BoundaryCache.ComponentSourceObservation common.positive ComponentSources.component
      ComponentSources.cut component Anchors.canonical Anchors.canonicalFolds) (same : actual.1 = sourceAnchor) :
      (let result : RefinementSources.Pair Anchors.canonical Anchors.canonicalFolds component.2.2 developedPath := by
         rcases actual with ⟨anchor, sources, observed⟩
         change anchor = sourceAnchor at same
         cases same
         exact ⟨sourceAnchor, sourceAnchor, sources, developedSources, observed, developedObserved⟩
       result.output) = CoherentNamed.add actual.2.2.output (CoherentNamed.neg developedObserved.output) := by
    rcases actual with ⟨anchor, sources, observed⟩
    change anchor = sourceAnchor at same
    cases same
    exact RefinementSources.Pair.output_original _
  exact retained sourceObserved source_anchor

/-- The actual independent native and target-one reference scans derive their same geometric Euler coefficient. -/
private theorem native_euler_count : Perimeter.whole.2.crossings = Quadrilateral.disk.eulerCharacteristic :=
  Perimeter.independent_euler_crossings.trans (euler_crossings.trans Quadrilateral.euler.symm)

/-- Both completed source observations compare through their actually derived independent scanner coefficients. -/
private def euler_pair : NamedEquivalent eulerObserved.output.name paired.output.name := by
  have reading := Eq.ndrec (motive := fun count : Int => NamedEquivalent paired.output.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) Anchors.canonicalFolds.1).name)
    source_difference native_euler_count
  exact eulerObserved.reading.trans reading.symm

/-- The actual singleton component fold reads the same retained nominal source-output head. -/
private def outer_meaning : NamedEquivalent balance.1.1.name sourceObserved.2.2.output.name := by
  have word := congrArg (fun entries : List (Fin ComponentSources.boundary.decomposition.components.length) =>
    Sum.sumList (entries.map fun index => (nominalSources.get index).2.2.output))
      ComponentSources.componentWord_singleton
  have outer := balance.1.2.2.1.trans word
  have singleton : Sum.sumList
      [(nominalSources.get ⟨0, by rewrite [ComponentSources.boundary_count]; decide⟩).2.2.output] =
      CoherentNamed.add (nominalSources.get ⟨0, by rewrite [ComponentSources.boundary_count]; decide⟩).2.2.output
        (CoherentNamed.Coherence.exact 0) := rfl
  have actual := outer.trans (singleton.trans
    (congrArg (fun head => CoherentNamed.add head (CoherentNamed.Coherence.exact 0)) nominal_head))
  let before := Eq.ndrec (motive := fun target => NamedEquivalent balance.1.1.name target)
    (NamedEquivalent.refl balance.1.1.name) (congrArg (fun value : CoherentNamed => value.name) actual)
  exact before.trans (Add.coherentAdd_zero_right sourceObserved.2.2.output)

/-- The retained nominal-minus-developed source relation reconstructs the actual Euler-plus-developed whole head. -/
private def outer_developed : NamedEquivalent balance.1.1.name
    (CoherentNamed.add eulerObserved.output developedObserved.output).name := by
  let nominal := sourceObserved.2.2.output
  let developed := developedObserved.output
  let zero := CoherentNamed.Coherence.exact 0
  have pairPlus : NamedEquivalent (CoherentNamed.add paired.output developed).name nominal.name := by
    let before := Eq.ndrec (motive := fun value : CoherentNamed => NamedEquivalent
      (CoherentNamed.add paired.output developed).name (CoherentNamed.add value developed).name)
      (NamedEquivalent.refl _) paired_output
    have cancel := Congruence.coherentAdd_respects nominal nominal
      (CoherentNamed.add (CoherentNamed.neg developed) developed) zero
      (NamedEquivalent.refl nominal.name) (Neg.coherentAdd_neg_left developed)
    exact before.trans ((Add.coherentAdd_assoc nominal (CoherentNamed.neg developed) developed).trans
      (cancel.trans (Add.coherentAdd_zero_right nominal)))
  have joined := Congruence.coherentAdd_respects eulerObserved.output paired.output developed developed
    euler_pair (NamedEquivalent.refl developed.name)
  exact outer_meaning.trans (joined.trans pairPlus).symm

/-- The genuine developed-minus-interior source head is computed once from its two saved original whole folds. -/
private def developedInterior := CoherentNamed.add developedObserved.output (CoherentNamed.neg balance.1.2.1)

/-- The actual SourceBalance whole head compares to the full retained developed-minus-interior source. -/
private def balance_developed : NamedEquivalent balance.output.name developedInterior.name := by
  let outer := balance.1.1
  let euler := eulerObserved.output
  let developed := developedObserved.output
  let interior := balance.1.2.1
  let zero := CoherentNamed.Coherence.exact 0
  let rest := CoherentNamed.add (CoherentNamed.neg interior) zero
  let tail := CoherentNamed.add (CoherentNamed.neg euler) rest
  have expanded : balance.output = CoherentNamed.add outer tail := balance.2.2.property
  let before := Eq.ndrec (motive := fun target => NamedEquivalent balance.output.name target)
    (NamedEquivalent.refl balance.output.name) (congrArg (fun value : CoherentNamed => value.name) expanded)
  have outerStep := Congruence.coherentAdd_respects outer (CoherentNamed.add euler developed) tail tail
    outer_developed (NamedEquivalent.refl tail.name)
  have exchange := coherentAdd_interchange euler developed (CoherentNamed.neg euler) rest
  have cancel := Congruence.coherentAdd_respects (CoherentNamed.add euler (CoherentNamed.neg euler)) zero
    (CoherentNamed.add developed rest) (CoherentNamed.add developed rest)
    (Neg.coherentAdd_neg_right euler) (NamedEquivalent.refl _)
  have finish := Congruence.coherentAdd_respects developed developed rest (CoherentNamed.neg interior)
    (NamedEquivalent.refl developed.name) (Add.coherentAdd_zero_right (CoherentNamed.neg interior))
  exact before.trans (outerStep.trans (exchange.trans (cancel.trans
    ((Add.coherentAdd_zero_left (CoherentNamed.add developed rest)).trans finish))))

/-- The retained canonical-minus-filled source head uses both actual completed independent interior folds. -/
@[expose] public def canonicalFilled := CoherentNamed.add interiorFolds.1 (CoherentNamed.neg interiorFolds.2.1)

/-- The full developed-minus-canonical-plus-filled source head is computed once with the genuine original operands. -/
private def developedResidual := CoherentNamed.add developedObserved.output (CoherentNamed.neg canonicalFilled)

/-- The actual nominal source balance retains the full developed and canonical-minus-filled operational residual. -/
private def balance_developed_filled : NamedEquivalent balance.output.name developedResidual.name :=
  balance_developed.trans (Congruence.coherentAdd_respects developedObserved.output developedObserved.output
    (CoherentNamed.neg balance.1.2.1) (CoherentNamed.neg canonicalFilled)
    (NamedEquivalent.refl developedObserved.output.name)
    (coherentNeg_respects balance.1.2.1 canonicalFilled interior_difference))

end Jacobian.Boundary.SurfaceReference.NativeFrame.NominalBoundary

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
namespace Jacobian.Boundary.SurfaceReference.NativeFrame.NominalBoundary

open Jacobian.Boundary
open Purelib.Topology.Surface.Triangulation
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Approximation.Gaussian.Arithmetic
open Traces.Sources.Chords

/-- Both actual whole-source banks compare through independently derived geometric Euler readings of the same period. -/
private def native_physical_source : NamedEquivalent Perimeter.output.name
    PhysicalSources.Normalized.Output.physicalOutput.name := by
  have native := Eq.ndrec (motive := fun count : Int => NamedEquivalent Perimeter.output.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) Anchors.canonicalFolds.1).name)
      Perimeter.source_period native_euler_count
  have physical := PhysicalSources.ComponentSources.physical_meaning.trans
    PhysicalSources.ComponentSources.euler_reading
  exact native.trans physical.symm

/-- The original source-frame scanner coefficient keeps the same retained canonical period units. -/
@[expose] public def relativePeriod := CoherentNamed.mul
  (CoherentNamed.Coherence.exact (PhysicalSources.Relative.SourceSewing.sourceCount : Canonical))
    Anchors.canonicalFolds.1

/-- The full frame/source head retains the actual frame-form fold beside its genuine source-frame period. -/
@[expose] public def frameSourceHead := CoherentNamed.add angularOutput relativePeriod

/-- The genuine nominal-minus-developed source pair has its retained full physical frame/source interpretation. -/
private def paired_frame_meaning : NamedEquivalent paired.output.name frameSourceHead.name :=
  native_source_difference.symm.trans
    (native_physical_source.trans PhysicalSources.Relative.SourceSewing.source_meaning)

/-- Actual source controllers identify the independent Euler source with that complete retained frame/source head. -/
private def euler_frame_meaning : NamedEquivalent eulerObserved.output.name frameSourceHead.name :=
  euler_pair.trans paired_frame_meaning

/-- The nominal whole source retains both its developed seam and the actual physical frame/source contribution. -/
private def outer_frame_developed : NamedEquivalent balance.1.1.name
    (CoherentNamed.add frameSourceHead developedObserved.output).name :=
  outer_developed.trans (Congruence.coherentAdd_respects eulerObserved.output frameSourceHead
    developedObserved.output developedObserved.output euler_frame_meaning
      (NamedEquivalent.refl developedObserved.output.name))

/-- The full frame/source residual retains developed, Euler and canonical-minus-filled source heads. -/
@[expose] public def frameResidual := CoherentNamed.add
  (CoherentNamed.add frameSourceHead developedObserved.output)
  (CoherentNamed.add (CoherentNamed.neg eulerObserved.output) (CoherentNamed.neg canonicalFilled))

/-- The actual source-balance output has its full retained frame/source residual without discarding any charge term.

The same physical and native source observations first compare through
independent geometric Euler readings. Their original physical split keeps
the full frame-form output and source-frame scanner inventory. Finite
operational congruence transports the actual signed source-balance fold;
no extending-frame zero, desired count or curvature identity is supplied.
-/
public def balance_frame_residual : NamedEquivalent balance.output.name frameResidual.name := by
  let outer := balance.1.1
  let euler := eulerObserved.output
  let interior := balance.1.2.1
  let zero := CoherentNamed.Coherence.exact 0
  let rest := CoherentNamed.add (CoherentNamed.neg interior) zero
  let tail := CoherentNamed.add (CoherentNamed.neg euler) rest
  let target := CoherentNamed.add (CoherentNamed.neg euler) (CoherentNamed.neg canonicalFilled)
  have expanded : balance.output = CoherentNamed.add outer tail := balance.2.2.property
  let before := Eq.ndrec (motive := fun value => NamedEquivalent balance.output.name value)
    (NamedEquivalent.refl balance.output.name) (congrArg (fun value : CoherentNamed => value.name) expanded)
  have replaceInterior := (Add.coherentAdd_zero_right (CoherentNamed.neg interior)).trans
    (coherentNeg_respects interior canonicalFilled interior_difference)
  have tailStep : NamedEquivalent tail.name target.name :=
    Congruence.coherentAdd_respects (CoherentNamed.neg euler) (CoherentNamed.neg euler)
      rest (CoherentNamed.neg canonicalFilled) (NamedEquivalent.refl _) replaceInterior
  exact before.trans (Congruence.coherentAdd_respects outer
    (CoherentNamed.add frameSourceHead developedObserved.output) tail target outer_frame_developed tailStep)

end Jacobian.Boundary.SurfaceReference.NativeFrame.NominalBoundary

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
