module

public import Purelib.Dynamics.Interval.Entropy.PrimitiveWords
public import Purelib.Dynamics.Interval.Entropy.OrbitFamily
public import Purelib.Dynamics.Interval.Entropy.SeparatedSet

/-!
# Quantitative topological entropy lower bounds and orbit counting

Public facade re-exporting:
- `PrimitiveWords`: Fibonacci growth (`3 ^ k ≤ 2 ^ k * fib (k + 2)`), exact
  enumeration `fibWords`, and `2 ^ k` cyclically inequivalent framed primitive
  periodic codes of length `4 + 5 * k`.
- `OrbitFamily`: universal three-cycle primitive word realization
  (`realizeThreeCycleWord`), cross-orbit `OrbitSeparation`, and `2 ^ k`
  pairwise-disjoint periodic orbits (`realizeFramedOrbit`).
- `SeparatedSet`: finite `(n, ε)`-separated families (`SeparatedFamily`),
  complete disjoint horseshoes (`horseshoeSeparatedFamily` with `2 ^ n` points),
  universal three-cycle entropy (`threeCycleSeparatedFamily` with `2 ^ k` points
  at horizon `3 * k + 1` and uniform gap `threeCycleGap`), and full Fibonacci
  itinerary realization (`threeCycleFibonacciItineraries`).
-/
