module

public import Purelib.Riemann.Paths.OwnerTracePath.Primitive.Payment
public import Purelib.Integration.Path.Primitive

open Purelib.Data.Rat (AccuracyRequest)
/-! # Primitive integrals on an original observed owner path

Every admitted integral edge is indexed by the two literal primitive
observations on its original link. The closing comparison supplies the
exact equivalence for the resulting primitive boundary.
-/

public section

namespace Purelib.Riemann.Paths.OwnerTracePath.OwnerPath.Primitive

open Purelib.Algebra.Quadratic.Pair.Polynomial (Coefficients Expression)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Integration.Path.Primitive
open Purelib.Integration.Program.Comparison (RefinementProgram)
open Purelib.Riemann.Paths.OwnerTraceReadings (Owner OwnerJoin)

variable {polynomial : Coefficients} {expression : Expression polynomial} {accuracy : AccuracyRequest}

namespace Tail

/-- Admitted integral edges over the exact original observed links.

Each head consumes the literal old source and target primitive channels.
The remaining edges start at that same original target cache.
-/
@[expose] def EdgePrograms :
    {start finish : Canonical} → {left : Owner (polynomial.eval start)} → {right : Owner (polynomial.eval finish)} →
    (path : OwnerPath polynomial start left finish right) → (first : Vertex expression start left accuracy) →
    Tail expression accuracy path first → Type 2
  | _, _, _, _, .nil _ _, _, _ => PUnit
  | _, _, _, _, .cons _ tail, first, observed =>
      PrimitiveEdge first.original.channel observed.1.original.channel × EdgePrograms tail observed.1 observed.2.2

/-- Assemble the existing integral path from the actual per-link integral edges in order. -/
def toPrimitivePath :
    {start finish : Canonical} → {left : Owner (polynomial.eval start)} → {right : Owner (polynomial.eval finish)} →
    (path : OwnerPath polynomial start left finish right) → (first : Vertex expression start left accuracy) →
    (observed : Tail expression accuracy path first) → EdgePrograms path first observed →
    PrimitivePath first.original.channel (Tail.last path first observed).original.channel
  | _, _, _, _, .nil _ _, first, _, _ => .nil first.original.channel
  | _, _, _, _, .cons _ tail, _, observed, edges =>
      .cons edges.1 (toPrimitivePath tail observed.1 observed.2.2 edges.2)

/-- Read the original programmes directly in their owner-link order. -/
def programs :
    {start finish : Canonical} → {left : Owner (polynomial.eval start)} → {right : Owner (polynomial.eval finish)} →
    (path : OwnerPath polynomial start left finish right) → (first : Vertex expression start left accuracy) →
    (observed : Tail expression accuracy path first) → EdgePrograms path first observed → List RefinementProgram
  | _, _, _, _, .nil _ _, _, _, _ => []
  | _, _, _, _, .cons _ tail, _, observed, edges =>
      edges.1.program :: programs tail observed.1 observed.2.2 edges.2

/-- The assembled integral path reads the same complete original programmes in the same order. -/
theorem toPrimitivePath_programs :
    ∀ {start finish : Canonical} {left : Owner (polynomial.eval start)} {right : Owner (polynomial.eval finish)}
      (path : OwnerPath polynomial start left finish right) (first : Vertex expression start left accuracy)
      (observed : Tail expression accuracy path first) (edges : EdgePrograms path first observed),
      (toPrimitivePath path first observed edges).programs = programs path first observed edges
  | _, _, _, _, .nil _ _, _, _, _ => rfl
  | _, _, _, _, .cons _ tail, _, observed, edges =>
      congrArg (List.cons edges.1.program) (toPrimitivePath_programs tail observed.1 observed.2.2 edges.2)

end Tail

namespace Spine

variable {start finish : Canonical} {left : Owner (polynomial.eval start)} {right : Owner (polynomial.eval finish)}
variable {path : OwnerPath polynomial start left finish right} (observed : Spine expression accuracy path)

/-- The original integral-edge bank on the complete retained primitive observation spine. -/
abbrev EdgePrograms := Tail.EdgePrograms path observed.first observed.2

/-- Assemble the original integral path with the same first observation and same last observation. -/
def toPrimitivePath (edges : observed.EdgePrograms) :
    PrimitivePath observed.first.original.channel observed.last.original.channel :=
  Tail.toPrimitivePath path observed.first observed.2 edges

/-- The path constructor retains every complete original programme, in order. -/
theorem toPrimitivePath_programs (edges : observed.EdgePrograms) :
    (observed.toPrimitivePath edges).programs = Tail.programs path observed.first observed.2 edges :=
  Tail.toPrimitivePath_programs path observed.first observed.2 edges

end Spine

namespace Closing.Comparison

variable {base : Canonical} {source target : Owner (polynomial.eval base)}
variable {returning : OwnerPath polynomial base source base target}
variable {observed : Spine expression accuracy returning} {join : OwnerJoin target source}
variable (compared : Comparison observed join)

/-- The retained closing comparison identifies the literal original last and first primitive channels. -/
def endpointEquivalent : NamedEquivalent observed.last.original.channel.name observed.first.original.channel.name :=
  compared.val.equivalent

/-- Close the integral path at the two actual original observed endpoints using their retained closing comparison. -/
def integralBoundary (edges : observed.EdgePrograms) : ClosedPrimitiveBoundary :=
  ⟨observed.first.original.channel, observed.last.original.channel, observed.toPrimitivePath edges,
    compared.endpointEquivalent⟩

/-- The exact integral of the closed primitive boundary is equivalent to zero. -/
def integralBoundary_zero (edges : observed.EdgePrograms) :
    NamedEquivalent (compared.integralBoundary edges).integralSum.name (CoherentNamed.Coherence.exact 0).name :=
  exactDifferential_closed_operational_zero (compared.integralBoundary edges)

end Closing.Comparison

end Purelib.Riemann.Paths.OwnerTracePath.OwnerPath.Primitive

end
