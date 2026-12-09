module

public import Purelib.Curves.Superelliptic.Basic
public import Purelib.Curves.Superelliptic.Branches
public import Purelib.Curves.Superelliptic.Monodromy
public import Purelib.Curves.Superelliptic.Periods
public import Purelib.Curves.Superelliptic.Periods.Hyperelliptic
public import Purelib.Curves.Superelliptic.Ramification
public import Purelib.Curves.Superelliptic.Topology.RiemannHurwitz

/-!
# Superelliptic curve constructions

Public facade re-exporting executable superelliptic curve inputs `y^m = f(x)`
(`m ≥ 2`, squarefree `f` of positive degree), computed ramification powers,
power-circuit monodromy, branch isolation and fibre frames, Riemann–Hurwitz
Euler characteristics, the uniform curve-only finite Riemann period theorem
`Curve.preparePeriods`, and its `m = 2` hyperelliptic recovery comparison.
-/
