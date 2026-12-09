module

public import Purelib.NumberTheory.Dirichlet.EulerProduct
public import Purelib.Approximation.Gaussian.Division.Prepared.Basic
import Purelib.Calculus.Analytic.ComplexVal.Division

/-! Productive division by Dirichlet L-values and zeta to the right of one. -/

public section
namespace Purelib.NumberTheory.Dirichlet

open Purelib.Approximation.Gaussian.Division (Prepared)
open Purelib.Calculus.Analytic.ComplexVal
open Purelib.Data.Gaussian.Basic (Canonical)

/-- The Euler product prepares division by the original L-value for every Gaussian rational with real part above one. -/
def dirichletLPrepared {q : Nat} (χ : DirichletChar q Canonical) (s : Canonical) (hRe : 1 < s.re) :
    Prepared (dirichletL χ s hRe).toChannel :=
  let floor := dirichletLNormFloor χ s hRe
  (dirichletL χ s hRe).prepareDivision floor.property.1 floor.property.2

/-- Use the trivial character's computed positive floor on the Riemann zeta channel. -/
def riemannZetaPrepared (s : Canonical) (hRe : 1 < s.re) : Prepared (riemannZeta s hRe).toChannel :=
  let floor := dirichletLNormFloor (DirichletChar.trivial (R := Canonical)) s hRe
  (riemannZeta s hRe).prepareDivision floor.property.1
    (normGe_of_eqv (eqv_symm (riemannZeta_eqv_dirichletL_trivial s hRe)) floor.property.2)

end Purelib.NumberTheory.Dirichlet
