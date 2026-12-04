module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialSweep
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialSweepBatch
import Purelib.Data.Rat.Interval.Bisection

/-! # Centered comparison of two independently prepared closed polynomial meshes -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Interval.Bisection (midpoint)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {input nextInput : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {proposal : MeshProposal prepared.flat.source}
  {mesh : SectionMesh proposal} {next : Prepared nextInput equation} {nextProposal : MeshProposal next.flat.source}
  {center : Vector3 Rational} {cones : TargetCones next center} {state : RadialSweep.State mesh}

namespace RadialSweep.Stop

/-- After all centered images are placed, the exact original mesh comparison is available. -/
@[expose] public def Projection (finish : Stop state cones) (right : SectionMesh nextProposal) : Type _ :=
  match finish with
  | .complete survey ready => TargetImages.Comparison (survey.targetImages ready) right
  | _ => PUnit

/-- Compare a placed endpoint using the retained images of its exact final cut mesh. -/
public def compare (finish : Stop state cones) (right : SectionMesh nextProposal) : finish.Projection right :=
  match finish with
  | .complete survey ready => survey.compare ready right
  | .unresolved .. | .exhausted .. | .straddles .. | .coordinates .. => PUnit.unit

end RadialSweep.Stop

/-- Compare two original closed meshes by rational projection from a common center.

The two input meshes belong to independent preparations of the same
polynomial on the same box. The default center is the box midpoint.
The returned finite attempt retains its exact target cones, original
source subdivision and remaining work. A placed endpoint undergoes the
shared face coverage, seam agreement and Euler comparison checks.
-/
public def compareCentered (mesh : SectionMesh proposal) (right : SectionMesh nextProposal) (budget : Nat)
    (center : Vector3 Rational := ⟨midpoint (box.axis 0), midpoint (box.axis 1), midpoint (box.axis 2)⟩) :
    Except (TargetCones.Refusal next center)
      ((cones : TargetCones next center) × (run : RadialSweep.Result mesh cones) × run.2.2.Projection right) :=
  match TargetCones.inspect next center with
  | .error failed => .error failed
  | .ok cones =>
    let run := RadialSweep.sweepBatched mesh cones budget
    .ok ⟨cones, run, run.2.2.compare right⟩

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut
