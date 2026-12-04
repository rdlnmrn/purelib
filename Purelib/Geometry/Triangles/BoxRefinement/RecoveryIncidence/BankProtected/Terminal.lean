module

public import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankProtected

/-! # Protected seam at the terminal bank

Read the seam from the protected path of the same bounded recovery run. The
path records the original seed and the actual ordered slot transport at each
selected flip, including when the run stops without recovery.
-/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- Read the protected entry from the path at the exact terminal bank.

Zero, limit and exhausted return the current entry; recovered returns the
selected flip's entry; clear follows the retained continuation. The path keeps
the equalities to the actual flips and their ordered slot transports.
-/
@[expose] def RecoveryBankIteration.Protected.terminal
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {first last a b : Canonical} (clear : ¬ StrictEdgeCrossing first last a b) :
    {fuel : Nat} → {faces : List CoordinateTriangle} → {previous : Refinement triangle faces} →
    {bank : retained.CurrentBank faces} →
    (run : RecoveryBankIteration retained first last fuel faces previous bank) →
    (seed : CyclicIndexedSeam.Protected bank a b) → run.Protected clear seed →
    CyclicIndexedSeam.Protected run.terminal.bank a b
  | _, _, _, _, .zero _, _, path
  | _, _, _, _, .limit _, _, path
  | _, _, _, _, .exhausted .., _, path => path.val
  | _, _, _, _, .recovered .., _, path => path.val
  | _, _, _, _, .clear _ _ _ _ _ _ _ _ _ next, _, path =>
    terminal clear next path.1.val path.2

/-- The supplied original seam reaches the actual terminal bank of the run.

The returned path records each selected flip and both ordered slot images;
the terminal entry is read from that same path and its original seed.
-/
@[expose] def RecoveryBankIteration.protectedTerminal
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {first last a b : Canonical} {fuel : Nat} {faces : List CoordinateTriangle}
    {previous : Refinement triangle faces} {bank : retained.CurrentBank faces}
    (run : RecoveryBankIteration retained first last fuel faces previous bank)
    (seed : CyclicIndexedSeam.Protected bank a b) (clear : ¬ StrictEdgeCrossing first last a b) :
    Σ path : run.Protected clear seed,
      {result : CyclicIndexedSeam.Protected run.terminal.bank a b // result = path.terminal clear run seed} :=
  let path := run.protect clear seed
  ⟨path, ⟨path.terminal clear run seed, rfl⟩⟩

/-- The returned terminal entry is the readback of its retained protected path. -/
theorem RecoveryBankIteration.protectedTerminal_eq
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {first last a b : Canonical} {fuel : Nat} {faces : List CoordinateTriangle}
    {previous : Refinement triangle faces} {bank : retained.CurrentBank faces}
    (run : RecoveryBankIteration retained first last fuel faces previous bank)
    (seed : CyclicIndexedSeam.Protected bank a b) (clear : ¬ StrictEdgeCrossing first last a b) :
    (run.protectedTerminal seed clear).2.val =
      (run.protectedTerminal seed clear).1.terminal clear run seed :=
  (run.protectedTerminal seed clear).2.property

end Purelib.Geometry.Triangles.BoxRefinement
