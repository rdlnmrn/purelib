module

public import Purelib.Polynomial.Dense.Roots.Tower.Reading.Sources
public import Purelib.Data.Gaussian.Norm.Radial
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Pre-observation radial source scheduling

The same original tower parameters and Gaussian leading coefficient determine
one root norm total, inverse and inverse norm. The original radial request
uses those exact retained bounds, and its cap supplies the same original
source schedule without repeating the inverse, norm or schedule computation.
-/

public section

namespace Purelib.Polynomial.Dense.Roots.Tower.Reading.Sources

open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Algebra.Ring (Weight)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction (Rational)

universe u

section

variable
  {K : Type u} [ring : CommRing K] [equality : DecidableEq K]
  {polynomial : DensePolynomial K} {tower : Tower K ring equality polynomial}
  {parent : Weight K} {gain radius target tolerance : Rational}
  {parameters : Parameters tower parent gain radius}

set_option genInjectivity false in
/-- Positivity, nonnegativity, and producer-equality laws for a radial source schedule request. -/
structure RadialLaws (budget : Budget parameters target tolerance) {embed : Canonical → K} {coefficient : Canonical}
    (leading : Leading tower embed coefficient) (separation width : Rational)
    (coefficientInverse : Canonical) (inverseNorm rootBound : Rational)
    (radial : Norm.Radial.Request radius rootBound inverseNorm width)
    (sources : Sources budget leading separation radial.cap) : Prop where
  /-- The same original pair-separation floor is positive. -/
  separationPositive : 0 < separation
  /-- The same original collar width is positive. -/
  widthPositive : 0 < width
  /-- The inverse is the original Gaussian inverse on that same coefficient. -/
  coefficientInverse_eq : coefficientInverse = coefficient⁻¹
  /-- The inverse norm uses the same retained coefficient inverse. -/
  inverseNorm_eq : inverseNorm = Norm.Basic.normSq coefficientInverse
  /-- The original inverse norm is nonnegative. -/
  inverseNormNonnegative : 0 ≤ inverseNorm
  /-- The bound is the same original parameter chain's structural total. -/
  rootBound_eq : rootBound = parameters.rootBoundTotal
  /-- The same root bound is nonnegative. -/
  rootBoundNonnegative : 0 ≤ rootBound
  /-- The radial request consumes exactly those same retained original values. -/
  radial_eq : radial = Norm.Radial.Request.prepare radius rootBound inverseNorm width
    parameters.radius_nonnegative rootBoundNonnegative inverseNormNonnegative widthPositive
  /-- Source scheduling consumes the same retained inverse and norm without recomputing either. -/
  sources_eq : sources = Sources.ofInverseNorm budget leading separation radial.cap
    separationPositive radial.cap_positive coefficientInverse coefficientInverse_eq inverseNorm inverseNorm_eq

set_option genInjectivity false in
/-- The original radial request and source schedule sharing their same retained coefficient and root-bound caches.

The original budget, leading invariant, pair-separation floor and collar
width remain indices. No candidate or model is supplied. Each exact
component equation refers to the original procedure on these same caches.
-/
structure Radial (budget : Budget parameters target tolerance) {embed : Canonical → K} {coefficient : Canonical}
    (leading : Leading tower embed coefficient) (separation width : Rational) where
  /-- The once-computed inverse of the original Gaussian leading coefficient. -/
  coefficientInverse : Canonical
  /-- The once-computed norm of that same original inverse. -/
  inverseNorm : Rational
  /-- The once-computed bound for all original root readings. -/
  rootBound : Rational
  /-- The actual original radial request using the same common radius, total, inverse norm and collar. -/
  radial : Norm.Radial.Request radius rootBound inverseNorm width
  /-- The same original source schedule, indexed by this exact retained radial cap. -/
  sources : Sources budget leading separation radial.cap
  /-- Positivity, nonnegativity, and producer-equality laws for all retained radial caches. -/
  laws : RadialLaws budget leading separation width coefficientInverse inverseNorm rootBound radial sources

end

constructive_injectivity Radial

namespace Radial

variable {K : Type u} [ring : CommRing K] [equality : DecidableEq K] {polynomial : DensePolynomial K}
variable {tower : Tower K ring equality polynomial} {parent : Weight K} {gain radius target tolerance : Rational}
variable {parameters : Parameters tower parent gain radius}
variable {embed : Canonical → K} {coefficient : Canonical}

/-- The exact original radial-request type with its four original scalar indices. -/
abbrev Request (radius rootBound inverseNorm width : Rational) :=
  Norm.Radial.Request radius rootBound inverseNorm width

/-- The original source schedule indexed by the same retained radial request's actual cap. -/
abbrev Source (budget : Budget parameters target tolerance) (leading : Leading tower embed coefficient)
    (separation : Rational) {rootBound inverseNorm width : Rational}
    (radial : Request radius rootBound inverseNorm width) := Sources budget leading separation radial.cap

/-- Assemble retained original request components with their exact original procedure equations.

The supplied inverse, norm and structural total are retained directly. The
original radial and source records consume those same cached values; this
constructor invokes no inverse, norm, parameter fold or request producer.
-/
@[expose] def ofRequests (budget : Budget parameters target tolerance) (leading : Leading tower embed coefficient)
    (separation width : Rational) (separationPositive : 0 < separation) (widthPositive : 0 < width)
    (coefficientInverse : Canonical) (coefficientInverseEq : coefficientInverse = coefficient⁻¹)
    (inverseNorm : Rational) (inverseNormEq : inverseNorm = Norm.Basic.normSq coefficientInverse)
    (rootBound : Rational) (rootBoundEq : rootBound = parameters.rootBoundTotal)
    (radial : Request radius rootBound inverseNorm width)
    (radialEq : radial = Norm.Radial.Request.prepare radius rootBound inverseNorm width
      parameters.radius_nonnegative (rootBoundEq.symm ▸ parameters.rootBoundTotal_nonnegative)
      (inverseNormEq.symm ▸ Norm.Basic.normSq_nonneg coefficientInverse) widthPositive)
    (sources : Source budget leading separation radial)
    (sourcesEq : sources = Sources.ofInverseNorm budget leading separation radial.cap
      separationPositive radial.cap_positive coefficientInverse coefficientInverseEq inverseNorm inverseNormEq) :
    Radial budget leading separation width :=
  { coefficientInverse, inverseNorm, rootBound, radial, sources
    laws :=
      { separationPositive, widthPositive, coefficientInverse_eq := coefficientInverseEq
        inverseNorm_eq := inverseNormEq
        inverseNormNonnegative := inverseNormEq.symm ▸ Norm.Basic.normSq_nonneg coefficientInverse
        rootBound_eq := rootBoundEq
        rootBoundNonnegative := rootBoundEq.symm ▸ parameters.rootBoundTotal_nonnegative
        radial_eq := radialEq, sources_eq := sourcesEq } }

/-- Compute one original radial cap and source schedule before observing any root or model.

The inverse, its norm and the same original parameter total are computed
once. One radial request supplies its cap to the source constructor, which
consumes the retained inverse and norm and prepares its schedule once.
-/
@[expose] def prepare (budget : Budget parameters target tolerance) (leading : Leading tower embed coefficient)
    (separation width : Rational) (separationPositive : 0 < separation) (widthPositive : 0 < width) :
    Radial budget leading separation width :=
  let coefficientInverse := coefficient⁻¹
  let inverseNorm := Norm.Basic.normSq coefficientInverse
  let rootBound := parameters.rootBoundTotal
  let radial := Norm.Radial.Request.prepare radius rootBound inverseNorm width parameters.radius_nonnegative
    parameters.rootBoundTotal_nonnegative (Norm.Basic.normSq_nonneg coefficientInverse) widthPositive
  let sources := Sources.ofInverseNorm budget leading separation radial.cap separationPositive radial.cap_positive
    coefficientInverse rfl inverseNorm rfl
  ofRequests budget leading separation width separationPositive widthPositive coefficientInverse rfl
    inverseNorm rfl rootBound rfl radial rfl sources rfl

/-- Retaining the same exact original components preserves the complete radial source preparation result. -/
theorem ofRequests_eq_prepare (budget : Budget parameters target tolerance) (leading : Leading tower embed coefficient)
    (separation width : Rational) (separationPositive : 0 < separation) (widthPositive : 0 < width)
    (coefficientInverse : Canonical) (coefficientInverseEq : coefficientInverse = coefficient⁻¹)
    (inverseNorm : Rational) (inverseNormEq : inverseNorm = Norm.Basic.normSq coefficientInverse)
    (rootBound : Rational) (rootBoundEq : rootBound = parameters.rootBoundTotal)
    (radial : Request radius rootBound inverseNorm width)
    (radialEq : radial = Norm.Radial.Request.prepare radius rootBound inverseNorm width
      parameters.radius_nonnegative (rootBoundEq.symm ▸ parameters.rootBoundTotal_nonnegative)
      (inverseNormEq.symm ▸ Norm.Basic.normSq_nonneg coefficientInverse) widthPositive)
    (sources : Source budget leading separation radial)
    (sourcesEq : sources = Sources.ofInverseNorm budget leading separation radial.cap
      separationPositive radial.cap_positive coefficientInverse coefficientInverseEq inverseNorm inverseNormEq) :
    ofRequests budget leading separation width separationPositive widthPositive coefficientInverse coefficientInverseEq
        inverseNorm inverseNormEq rootBound rootBoundEq radial radialEq sources sourcesEq =
      prepare budget leading separation width separationPositive widthPositive := by
  cases coefficientInverseEq
  cases inverseNormEq
  cases rootBoundEq
  cases radialEq
  cases sourcesEq
  rfl

variable {budget : Budget parameters target tolerance} {leading : Leading tower embed coefficient}
variable {separation width : Rational}

/-- The same original pair-separation floor is positive. -/
theorem separationPositive (request : Radial budget leading separation width) : 0 < separation :=
  request.laws.separationPositive

/-- The same original collar width is positive. -/
theorem widthPositive (request : Radial budget leading separation width) : 0 < width :=
  request.laws.widthPositive

/-- The inverse is the original Gaussian inverse on that same coefficient. -/
theorem coefficientInverse_eq (request : Radial budget leading separation width) :
    request.coefficientInverse = coefficient⁻¹ :=
  request.laws.coefficientInverse_eq

/-- The inverse norm uses the same retained coefficient inverse. -/
theorem inverseNorm_eq (request : Radial budget leading separation width) :
    request.inverseNorm = Norm.Basic.normSq request.coefficientInverse :=
  request.laws.inverseNorm_eq

/-- The original inverse norm is nonnegative. -/
theorem inverseNormNonnegative (request : Radial budget leading separation width) : 0 ≤ request.inverseNorm :=
  request.laws.inverseNormNonnegative

/-- The bound is the same original parameter chain's structural total. -/
theorem rootBound_eq (request : Radial budget leading separation width) :
    request.rootBound = parameters.rootBoundTotal :=
  request.laws.rootBound_eq

/-- The same root bound is nonnegative. -/
theorem rootBoundNonnegative (request : Radial budget leading separation width) : 0 ≤ request.rootBound :=
  request.laws.rootBoundNonnegative

/-- The radial request consumes exactly those same retained original values. -/
theorem radial_eq (request : Radial budget leading separation width) :
    request.radial = Norm.Radial.Request.prepare radius request.rootBound request.inverseNorm width
      parameters.radius_nonnegative request.rootBoundNonnegative request.inverseNormNonnegative
      request.widthPositive :=
  request.laws.radial_eq

/-- Source scheduling consumes the same retained inverse and norm without recomputing either. -/
theorem sources_eq (request : Radial budget leading separation width) :
    request.sources = Sources.ofInverseNorm budget leading separation request.radial.cap
      request.separationPositive request.radial.cap_positive request.coefficientInverse
      request.coefficientInverse_eq request.inverseNorm request.inverseNorm_eq :=
  request.laws.sources_eq

/-- The source schedule supplies its retained positive initial original-polynomial sample tolerance. -/
theorem initial_positive (request : Radial budget leading separation width) :
    0 < request.sources.schedule.val.initial := request.sources.initial_positive

/-- Source scheduling retains this same cached original Gaussian inverse. -/
theorem sources_inverse_eq (request : Radial budget leading separation width) :
    request.sources.scaling.coefficientInverse = request.coefficientInverse :=
  congrArg (fun sources => sources.scaling.coefficientInverse) request.sources_eq

/-- Source scheduling retains this same cached original inverse norm. -/
theorem sources_norm_eq (request : Radial budget leading separation width) :
    request.sources.scaling.inverseNorm = request.inverseNorm :=
  congrArg (fun sources => sources.scaling.inverseNorm) request.sources_eq

/-- The original source cap is this same retained radial request's cap. -/
abbrev cap (request : Radial budget leading separation width) := request.radial.cap

/-- Reading the original source cap returns this same stored radial cap exactly. -/
theorem cap_eq (request : Radial budget leading separation width) : request.cap = request.radial.cap := rfl

/-- View the same retained radial request at the original total and source norm indices without reconstructing it. -/
@[expose] def originalRadial (request : Radial budget leading separation width) :
    Norm.Radial.Request radius parameters.rootBoundTotal request.sources.scaling.inverseNorm width :=
  request.sources_norm_eq.symm ▸ (request.rootBound_eq ▸ request.radial)

/-- Scalar cap projection commutes with the two exact original index transports. -/
private theorem transported_cap {radius oldRoot newRoot oldNorm newNorm width : Rational}
    (request : Norm.Radial.Request radius oldRoot oldNorm width) (rootEq : oldRoot = newRoot)
    (normEq : oldNorm = newNorm) :
    (normEq ▸ (rootEq ▸ request) : Norm.Radial.Request radius newRoot newNorm width).cap = request.cap := by
  cases rootEq
  cases normEq
  rfl

/-- The exact original-index view preserves the same retained radial cap. -/
theorem originalRadial_cap (request : Radial budget leading separation width) :
    request.originalRadial.cap = request.radial.cap :=
  transported_cap request.radial request.rootBound_eq request.sources_norm_eq.symm

end Radial
end Purelib.Polynomial.Dense.Roots.Tower.Reading.Sources

end
