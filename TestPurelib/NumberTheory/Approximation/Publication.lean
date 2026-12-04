module

import papers.RFAP.RFAP2
import papers.CCL.CCL

/-!
# Publication access to retained unreserved sharpness constructions

Only the promised publication facades are imported. The checks exercise
their public constructor, projection and transport paths without importing
the mathematical owners separately or reducing private proof bodies.
-/

namespace TestPurelib.NumberTheory.Approximation.Publication

open Purelib
open Purelib.NumberTheory.Approximation.Dirichlet.Critical
open Purelib.Data.CCL

example := @Robust.WindowHistory.ofRobustRun
example := @Run.criticalBadWindowRun
example := @Robust.Run.criticalFullyRobustRun
example := @Robust.WindowHistory.extend
example := @Robust.WindowHistory.extendRequests
example := @Robust.WindowHistory.Extension.windowsEq
example := @Robust.WindowHistory.Extension.nested
example := @Robust.WindowHistory.Extension.earlierConsecutive
example := @Robust.WindowHistory.Extension.earlierViolation
example := @Robust.WindowHistory.scalesStrict

example := @CCL.History.reserve
example := @CCL.History.ofWindowHistory
example := @CCL.History.extend
example := @CCL.History.Extension.next
example := @CCL.History.Extension.prefixStart_state
example := @CCL.History.Extension.prefixStart_inverse
example := @CCL.History.Extension.windowsEq
example := @CCL.History.Extension.windowCount
example := @CCL.History.Extension.wordEq
example := @CCL.History.Extension.wordLength
example := @CCL.History.Extension.nested
example := @CCL.History.Extension.earlierWordRepresented
example := @CCL.History.Extension.earlierConsecutive
example := @CCL.History.Extension.earlierViolation

example := @Encoding.Prefix.Enclosure.refine
example := @Encoding.Prefix.Enclosure.realize
example := @Encoding.Prefix.Enclosure.Realization.fractionRepresented
example := @Geometry.CCL.Prefix.Path.build
example := @Geometry.CCL.Prefix.Path.result_word

end TestPurelib.NumberTheory.Approximation.Publication
