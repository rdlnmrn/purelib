module

public import Purelib.Topology.Chern.Analytic.LogarithmBridge
public import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.Antipodal
public import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.ArgumentEnclosure
public import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.Reflection
public import Purelib.Topology.Chern.Analytic.PeriodicHolonomy
public import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.SlopeBounds
public import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.Imaginary
public import Purelib.Topology.Chern.Analytic.BerryHolonomy

/-!
# Optional analytic comparison layer for 2D Chern numbers

Public facade for the optional transcendental/CCL comparison layer validating Purelib's
rational 2D Chern theory (`Purelib.Topology.Chern`) against the classical physics formulas:
- CCL charted-logarithm cocycle identity and classical FHS Berry-curvature sum agreement
  (`Analytic.LogarithmBridge`), and
- continuous Berry-connection parallel-transport holonomy and Gauss–Bonnet bridge
  (`Analytic.BerryHolonomy`).
-/
