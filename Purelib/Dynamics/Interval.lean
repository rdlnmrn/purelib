module

public import Purelib.Dynamics.Interval.Input
public import Purelib.Dynamics.Interval.Separation
public import Purelib.Dynamics.Interval.ReturnSite
public import Purelib.Dynamics.Interval.PeriodOne
public import Purelib.Dynamics.Interval.DirectThree
public import Purelib.Dynamics.Interval.PeriodWord
public import Purelib.Dynamics.Interval.PeriodicOrbit
public import Purelib.Dynamics.Interval.Persistent

/-!
# Constructive period three for rational polynomial interval maps

This facade exposes the validated input contract (`Input`, `Input.ofStart`,
`checkRaw`), the total period-three theorem (`PeriodThree.construct`),
individual period constructors (`constructPeriodOne`, `constructDirectThree`,
`constructPullbackWord`), owned positive separation certificates
(`OrbitSeparation`), and persistent CCL request cursors (`OrbitCursor`).
-/
