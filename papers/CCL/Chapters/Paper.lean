module
public import Purelib.Approximation.Gaussian.Exponential.CCL.Output
public import Purelib.Approximation.Gaussian.Exponential.Law
public import Purelib.Approximation.Gaussian.Logarithm.Chart.CCL.Output
public import Purelib.Approximation.Gaussian.Logarithm.Chart.Selection
public import Purelib.Approximation.Gaussian.Logarithm.Law
public import Purelib.Approximation.Gaussian.Logarithm.Positive.CCL.Output
public import Purelib.Approximation.Gaussian.Name.CCL.Contract
public import Purelib.Approximation.Gaussian.Name.CCL.Grammar
public import Purelib.Data.CCL.Encoding.Block.Contraction
public import Purelib.Data.CCL.Encoding.Cylinder
public import Purelib.Data.CCL.Encoding.Encoder.Canonical
public import Purelib.Data.CCL.Encoding.Parser.Semantics.Basic
public import Purelib.Data.CCL.Encoding.Parser.Syntax.Chunks
public import Purelib.Data.CCL.Encoding.Prefix.Tower
public import Purelib.Data.CCL.Encoding.Transducer
public import Purelib.Data.CCL.Name.Boxed.Output
public import Purelib.Data.CCL.Transducer.Emission.Semantics.Step
public import Purelib.Data.CCL.Transducer.Machine.Advance
public import Purelib.Data.CCL.Transducer.Machine.Grammar.Step
public import Purelib.Data.CCL.Transducer.Machine.Semantics.Basic
public import Purelib.Data.Gaussian.Coordinates.Rotation
public import Purelib.Data.Gaussian.Power.Residual.Bounds
public import Purelib.Data.List.BinaryPrefix.Gauge
public import Purelib.Data.Rat.Fraction.Order
public import Purelib.Data.Rat.Fraction.Power.Order
public import Purelib.Geometry.Polynomial.Path.Clearance.Nonzero
public import Purelib.Geometry.Polynomial.Path.Clearance.UnitCircle
public import Purelib.Geometry.Polynomial.Path.Clearance.WithBound
public import Purelib.Geometry.Rational.Affine.Segment
public import Purelib.Geometry.Rational.Box.CenteredSquare
public import Purelib.Geometry.Rational.Box.Segment
public import Purelib.Integration.Polynomial.Rational.Antiderivative
public import Purelib.Integration.Program.Rational.Cached
public import Purelib.Integration.Program.Rational.Name
public import Purelib.Polynomial.Ascending.Rational.Integral
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Perturbation
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor.Uniform
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Derivative.Uniform
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Perturbation.Derivative
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Perturbation.Value
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Taylor
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Taylor.Uniform
public import Purelib.Polynomial.Dense.Gaussian.Derivative.Monomial
public import Purelib.Polynomial.Dense.Gaussian.Extensionality
public import Purelib.Polynomial.Dense.Gaussian.Majorant
public import Purelib.Polynomial.Laurent.Secant
public import Purelib.Polynomial.Winding.Box.Rouche
public import Purelib.RootIsolation.Isolation.Owner.Region.Uniqueness
public import Purelib.RootIsolation.Power.Bounds
public import Purelib.RootIsolation.Power.Clearance.Box.Transport
public import Purelib.RootIsolation.Power.Unit.Box.Residual
public import Purelib.RootIsolation.Power.Unit.Circuit.Clearance
public import Purelib.RootIsolation.Power.Unit.Circuit.Product
public import Purelib.RootIsolation.Power.Unit.Segment.Bounds
public import Purelib.RootIsolation.Power.Unit.Segment.Homotopy
public import Purelib.RootIsolation.Power.Unit.Segment.Power
public import Purelib.RootIsolation.Power.Unit.Segment.Product
public import Purelib.RootIsolation.Power.Unit.Segment.Residual
public import Purelib.RootIsolation.Power.Unit.Source.Refinement
public import Purelib.RootIsolation.Progressive.Chamber.Cycle.Divisibility
public import Purelib.RootIsolation.Progressive.Chamber.Cycle.PowerLift
public import Purelib.RootIsolation.Progressive.Chamber.FTA
public import Purelib.RootIsolation.Progressive.Closure.CCL.Output
public import Purelib.RootIsolation.Progressive.Closure.Laws
public import Purelib.RootIsolation.Progressive.Continuation.CCL.Output
public import Purelib.RootIsolation.Progressive.Continuation.Residual
public import Purelib.RootIsolation.Progressive.HigherChamber.CCL.Request
public import Purelib.RootIsolation.Progressive.Owner.Transfer
public import Purelib.RootIsolation.Progressive.Power.EqualNorm.Move.Path
public import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Monodromy
public import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Return
public import Purelib.RootIsolation.Winding.Box.UnitSquare
public import Purelib.Tactic.Omega.Coefficients
public import Purelib.Tactic.QuotientFreeOmega

/-!
# Public API for the constructive CCL-1 and CCL-2 papers

Umbrella facade re-exporting the constructive complex continued-logarithm
encoding, parsing, cylinder, boxed-name, and productive transducer layers
(CCL-1), together with coherent Gaussian arithmetic, exponential and charted
logarithm operations, finite polynomial and refinement-program integration, and
effective algebraic closure over progressive polynomial roots (CCL-2).
-/
