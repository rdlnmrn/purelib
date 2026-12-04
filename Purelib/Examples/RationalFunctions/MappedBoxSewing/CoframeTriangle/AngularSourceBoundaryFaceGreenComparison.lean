module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.RawRadialCanonicalRawWord
import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularSourceBoundaryFaceGreenSources
import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.RawRadialCanonicalRawWordComparison

import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularSourceBoundaryPeriod

import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.RawRadialCanonical

import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Equivalence

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Coframe.Triangle.Angular.Source.Boundary.FaceGreen

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Raw.Radial.Canonical

/-- Actual six terminal sources reach their own period through genuine Green, raw and endpoint payments. -/
private def terminalPeriod : NamedEquivalent Period.output.name period.1.name :=
  terminalRaw.trans RawWord.sourcePeriod

/-- The final comparison keeps the original terminal-to-raw and raw-to-period controllers in their exact order. -/
private theorem terminal_period_original : terminalPeriod = terminalRaw.trans RawWord.sourcePeriod := by rfl


end Coframe.Triangle.Angular.Source.Boundary.FaceGreen

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
