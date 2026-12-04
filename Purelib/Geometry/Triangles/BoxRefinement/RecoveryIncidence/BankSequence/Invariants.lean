module

public import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankSequence

/-! # Invariants of ordered bank recovery

The actual attempted prefix preserves its input vertices and strict-interior
uniqueness, including the terminal state of an inconclusive attempt.
-/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- Every vertex of the final faces occurs among the original input faces.

At a stopped request this uses that run's actual terminal faces. At a recovered
request it follows the retained suffix back through the head's terminal faces.
-/
theorem RecoveryBankSequence.vertex_origin
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {requests : List RecoveryBankRequest} {faces : List CoordinateTriangle}
    {previous : Refinement triangle faces} {bank : retained.CurrentBank faces}
    (sequence : RecoveryBankSequence retained requests faces previous bank)
    (vertex : Canonical) (output : HasVertex sequence.faces vertex) : HasVertex faces vertex := by
  induction sequence with
  | nil => exact output
  | stopped run _ => exact run.terminal_vertex_origin vertex output
  | cons run _ tail ih => exact run.terminal_vertex_origin vertex (ih output)

/-- The final retained refinement preserves strict-interior uniqueness.

Each attempted run transports uniqueness to its own terminal refinement, and
the suffix begins at precisely that refinement and its retained bank.
-/
theorem RecoveryBankSequence.strictInteriorUnique
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {requests : List RecoveryBankRequest} {faces : List CoordinateTriangle}
    {previous : Refinement triangle faces} {bank : retained.CurrentBank faces}
    (sequence : RecoveryBankSequence retained requests faces previous bank)
    (unique : previous.StrictInteriorUnique) : sequence.refinement.StrictInteriorUnique := by
  induction sequence with
  | nil => exact unique
  | stopped run _ => exact run.terminal_strictInteriorUnique unique
  | cons run _ tail ih => exact ih (run.terminal_strictInteriorUnique unique)

end Purelib.Geometry.Triangles.BoxRefinement
