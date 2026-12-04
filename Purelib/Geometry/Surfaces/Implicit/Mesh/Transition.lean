module

public import Purelib.Geometry.Surfaces.Implicit.Mesh
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift
import Purelib.Data.Rat.Interval.Bisection.Bracket

/-!
# Finite transitions between independently prepared implicit meshes

An actual retained crossing sample of the source mesh is read in the
target's original tetrahedral partition. The target's clearance is
tested against the same cached bracket value. A return transition
uses the precise target face coordinates produced by that step.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation (Corner)

variable {box : Box} {leftInput rightInput : SectionInput box} {equation : Sparse Rational 3}
  {left : Prepared leftInput equation} {right : Prepared rightInput equation}
  {leftProposal : MeshProposal left.flat.source} {rightProposal : MeshProposal right.flat.source}
  {index : Fin left.flat.faceCount} {weights : Fin 3 → Rational}

namespace FaceLift

set_option genInjectivity false in
/-- One checked transition between the original mesh faces at a retained rational crossing sample. -/
public structure Transition (leftMesh : SectionMesh leftProposal) (rightMesh : SectionMesh rightProposal)
    (seed : FaceLift left index weights) (depth : Nat) where
  /-- The exact finite observation of the original source fiber. -/
  sample : seed.CrossingSample depth
  /-- The already observed residual fits the target partition clearance. -/
  covered : ratAbs sample.bracket.lowerValue < right.clearance.margin
  /-- The exact target face and certified coordinates of the same spatial observation. -/
  target : LocatedFace right sample.point
  /-- The target owner is the original near-zero location procedure's result. -/
  target_eq : target = right.locateNearFace sample.point sample.inside (sample.value_eq ▸ covered)
  /-- The source face reads the exact original cyclic keys in the accepted source mesh. -/
  sourceKeys : ∀ slot : Fin 3,
    MeshProposal.SameKey (leftProposal.keys (⟨index, slot⟩ : Corner leftMesh.owner).vertex)
      (left.flat.source index slot)
  /-- The target face reads the exact original cyclic keys in the accepted target mesh. -/
  targetKeys : ∀ slot : Fin 3,
    MeshProposal.SameKey (rightProposal.keys (⟨target.index, slot⟩ : Corner rightMesh.owner).vertex)
      (right.flat.source target.index slot)

set_option genInjectivity false in
/-- The finite source observation either fits the target clearance or retains its unresolved comparison. -/
public inductive TransitionOutcome (leftMesh : SectionMesh leftProposal) (rightMesh : SectionMesh rightProposal)
    (seed : FaceLift left index weights) (depth : Nat) where
  /-- The exact sampled bracket value did not pass the target's finite clearance test. -/
  | uncovered (sample : seed.CrossingSample depth) (unresolved : ¬ ratAbs sample.bracket.lowerValue <
      right.clearance.margin)
  /-- The target's original mesh face and coordinates were recovered from the retained sample. -/
  | covered (step : Transition leftMesh rightMesh seed depth)

/-- Locate a retained source sample using its already established target clearance. -/
@[expose] public def transitionOfSample (seed : FaceLift left index weights) (leftMesh : SectionMesh leftProposal)
    (rightMesh : SectionMesh rightProposal) {depth : Nat} (sample : seed.CrossingSample depth)
    (covered : ratAbs sample.bracket.lowerValue < right.clearance.margin) :
    Transition leftMesh rightMesh seed depth :=
  let target := right.locateNearFace sample.point sample.inside (sample.value_eq ▸ covered)
  ⟨sample, covered, target, rfl, fun slot => leftMesh.corner_key ⟨index, slot⟩,
    fun slot => rightMesh.corner_key ⟨target.index, slot⟩⟩

/-- Refine the actual source crossing once and test its cached observation against the target. -/
public def transition (seed : FaceLift left index weights) (leftMesh : SectionMesh leftProposal)
    (rightMesh : SectionMesh rightProposal) (depth : Nat) :
    TransitionOutcome leftMesh rightMesh seed depth :=
  let sample := seed.crossingSample depth
  if covered : ratAbs sample.bracket.lowerValue < right.clearance.margin then
    .covered (seed.transitionOfSample leftMesh rightMesh sample covered)
  else
    .uncovered sample covered

namespace Transition

variable {leftMesh : SectionMesh leftProposal} {rightMesh : SectionMesh rightProposal}
  {seed : FaceLift left index weights} {depth : Nat}

/-- Use the exact target face and certified weights as the seed for the opposite transition. -/
public def returnToSource (step : Transition leftMesh rightMesh seed depth) (returnDepth : Nat) :
    TransitionOutcome rightMesh leftMesh step.target.lift returnDepth :=
  step.target.lift.transition rightMesh leftMesh returnDepth

/-- Pay the finite return sample's displacement from the original transition observation.

The right bracket width pays the finite clock refinement. The saved
forward residual over the right slope floor pays the original
observation's displacement from the right root clock. The original
right tetrahedron's coordinate width converts the clock allowance.
-/
public theorem returnSample_gap (step : Transition leftMesh rightMesh seed depth)
    {returnDepth : Nat} (returned : Transition rightMesh leftMesh step.target.lift returnDepth) (axis : Fin 3) :
    let original := step.target.original
    ratAbs (step.sample.point axis - returned.sample.point axis) ≤
      (returned.sample.bracket.interval.width +
        ratAbs step.sample.bracket.lowerValue / original.attempt.clockFloor) *
          ((rightInput.partition.leaves.get original.leaf).axis axis).width := by
  let residual := ratAbs step.sample.bracket.lowerValue
  have exactResidual : ratAbs (equation.eval step.sample.point) ≤ residual :=
    (congrArg ratAbs step.sample.value_eq.symm).le
  have paid := step.target.sample_gap residual exactResidual returnDepth axis
  have sameBracket := (step.target.refined_bracket_agrees returnDepth).1.trans
    (congrArg Bracket.interval returned.sample.bracket_eq).symm
  have width := congrArg Bounds.width sameBracket
  dsimp only at paid width
  rw [← returned.sample.sample_eq axis, width] at paid
  exact paid

end Transition

end FaceLift

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
