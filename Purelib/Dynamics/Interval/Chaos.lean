module

public import Purelib.Dynamics.Interval.Chaos.Schedule
public import Purelib.Dynamics.Interval.Chaos.NestedPullback
public import Purelib.Dynamics.Interval.Chaos.MonotoneAB
public import Purelib.Dynamics.Interval.Chaos.ScrambledPair

/-!
# Constructive Li–Yorke chaos and scrambled pairs on real intervals

Public facade exporting approximate order bounds `ApproxLe`, constructive cotransitivity,
contracting nested pullback towers (`RationalTower`, `LinkChain`, `MonotoneABSystem`),
the universal theorem `ScrambledPair.build` and parameterized family `ScrambledPair.ofStreams`
for every validated three-cycle `Input`, and the fast pure-rational specialization
`MonotoneABSystem.buildScrambledPair`.
-/
