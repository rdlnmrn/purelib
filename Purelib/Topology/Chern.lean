module

public import Purelib.LinearAlgebra.Matrix.Hermitian.SignIteration
public import Purelib.Topology.Chern.RayCocycle
public import Purelib.Topology.Chern.TorusGrid
public import Purelib.Topology.Chern.DiscreteChern
public import Purelib.Topology.Chern.BlochSymbol
public import Purelib.Topology.Chern.Prepare
public import Purelib.Topology.Chern.DiracJump
public import Purelib.Topology.Chern.TwoBandDegree
public import Purelib.Topology.Chern.BulkBoundary.TwoBandHatsugai
public import Purelib.Topology.Chern.BulkBoundary.StripModel
public import Purelib.Topology.Chern.BulkBoundary.HalfPlaneFlow
public import Purelib.Topology.Chern.BulkBoundary.RationalCombesThomas
public import Purelib.Topology.Chern.BulkBoundary.CayleySuspension

/-!
# Rational 2D Chern numbers and 2D bulk–boundary correspondence

Public transcendental-free facade for Purelib's strictly finite, axiom-free theory of
2D Chern numbers and 2D bulk–boundary correspondence over `ℚ(i)`:
- exact integer ray 2-cocycle and discrete torus Chern number (`RayCocycle`, `TorusGrid`,
  `DiscreteChern`),
- Roberts rational matrix-sign iteration, bivariate Bloch symbols, unnormalized frames,
  certified preparation, and all five intrinsic invariance theorems (`SignIteration`,
  `BlochSymbol`, `Prepare`),
- 3D discrete Stokes cancellation and rational Dirac Jacobian chirality jumps (`DiracJump`),
- Wildberger-style rational 2-band Bloch-ray crossing degree (`TwoBandDegree`),
- 2-band algebraic bulk–boundary correspondence via Hatsugai's winding bridge
  (`BulkBoundary.TwoBandHatsugai`), and
- general finite-range multi-band bulk–boundary correspondence via purely rational
  Combes–Thomas geometric decay and rational Cayley unitary suspension (`BulkBoundary.StripModel`,
  `BulkBoundary.HalfPlaneFlow`, `BulkBoundary.RationalCombesThomas`,
  `BulkBoundary.CayleySuspension`).

This facade has zero transitive imports from transcendental calculus (`exp`, `log`, `sin`,
`cos`, `pi`). For the optional comparison layer proving equivalence with classical
logarithmic/Berry-holonomy/exponential formulas, import `Purelib.Topology.Chern.Analytic`.
-/
