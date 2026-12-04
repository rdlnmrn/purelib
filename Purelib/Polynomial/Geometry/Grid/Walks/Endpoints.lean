module

public import Purelib.Polynomial.Geometry.Grid.Walks

/-! # Distinct endpoints of an oriented adjacent grid edge -/

namespace Purelib.Polynomial.Geometry.Grid.Walks.Edge

open Purelib.Data.Gaussian.Basic (Canonical re im)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Geometry.ClearPath (GaussianPolynomial)

variable {polynomial : GaussianPolynomial} {ambient : Box} {grid : ClearGrid polynomial ambient}

/-- An oriented adjacent grid edge has distinct endpoints, in either direction. -/
public theorem endpoints_ne {start finish : Canonical} (edge : Edge grid start finish) : start ≠ finish := by
  induction edge with
  | horizontal interval _ _ _ => exact fun equal => interval.ordered.ne (congrArg re equal)
  | vertical interval _ _ _ => exact fun equal => interval.ordered.ne (congrArg im equal)
  | reverse edge ih => exact Ne.symm ih

end Purelib.Polynomial.Geometry.Grid.Walks.Edge
