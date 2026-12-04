module

public import Purelib.Geometry.Plane.Metric.Curvature
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Retained original numeric metric, connection and curvature values

An original curvature cache stores its matrix and Gaussian scalar while its
metric/connection parents remain indices. This cache retains those original
numeric parents too, so dependent construction consumes each actual object
once rather than reconstructing a runtime implicit index. No matrix or scalar
is copied into a second observation owner.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Curvature

open Purelib.Data.Rat.Fraction (Rational)

set_option genInjectivity false in
/-- The original numeric metric-to-curvature chain at the same admitted point and supplied expression bank.

Each field is an existing correctness-bearing object. The retained-bank
equality links that original metric differential to the same partial bank;
all later fields depend on those exact retained earlier objects. -/
structure Values {metric : Field} {partials : Field.Expressions metric}
    (expressions : Connection.Expressions metric partials) (point : Point Rational)
    (admitted : metric.Admitted point) where
  /-- The original admitted metric point cache. -/
  data : Field.Differential metric point admitted
  /-- The metric point cache retains that same original partial-expression bank. -/
  retained : data.expressions = partials
  /-- The original connection consuming that exact numeric metric cache. -/
  connection : Connection data
  /-- The actual original differentiated connection consuming those same parents. -/
  differential : Connection.Differential expressions data retained connection
  /-- The actual original curvature cache of that same differentiated connection. -/
  curvature : Curvature differential

constructive_injectivity Values

namespace Values

variable {metric : Field} {partials : Field.Expressions metric}
variable {expressions : Connection.Expressions metric partials} {point : Point Rational}
variable {admitted : metric.Admitted point} {data : Field.Differential metric point admitted}
variable {retained : data.expressions = partials} {connection : Connection data}
variable {differential : Connection.Differential expressions data retained connection}

/-- Adopt the supplied original complete numeric chain without rebuilding any of its objects. -/
@[expose] def ofCurvature (curvature : Curvature differential) : Values expressions point admitted :=
  ⟨data, retained, connection, differential, curvature⟩

/-- The adopted chain retains the same actual metric point cache. -/
theorem ofCurvature_data (curvature : Curvature differential) :
    (ofCurvature curvature).data = data := rfl

/-- The adopted chain retains the same actual connection cache. -/
theorem ofCurvature_connection (curvature : Curvature differential) :
    (ofCurvature curvature).connection = connection := rfl

/-- The adopted chain retains the same actual differentiated connection cache. -/
theorem ofCurvature_differential (curvature : Curvature differential) :
    (ofCurvature curvature).differential = differential := rfl

/-- The adopted chain retains the same actual curvature cache. -/
theorem ofCurvature_curvature (curvature : Curvature differential) :
    (ofCurvature curvature).curvature = curvature := rfl

/-- Complete the numeric connection and curvature chain once from the supplied original metric point cache. -/
@[expose] def ofData (expressions : Connection.Expressions metric partials)
    (data : Field.Differential metric point admitted) (retained : data.expressions = partials) :
    Values expressions point admitted :=
  let connection := Connection.ofDifferential data
  let differential := Connection.Differential.ofConnection expressions data retained connection
  let curvature := Curvature.ofDifferential differential
  ofCurvature curvature

/-- Construction from supplied original metric data preserves that exact numeric cache. -/
theorem ofData_data (expressions : Connection.Expressions metric partials)
    (data : Field.Differential metric point admitted) (retained : data.expressions = partials) :
    (ofData expressions data retained).data = data := rfl

/-- Evaluate each original numeric stage once from the same retained metric and connection-expression banks. -/
@[expose] def ofExpressions (expressions : Connection.Expressions metric partials)
    (point : Point Rational) (admitted : metric.Admitted point) : Values expressions point admitted :=
  let data := Field.Differential.ofPoint partials point admitted
  ofData expressions data rfl

/-- Transport the same completed numeric curvature chain to an equal original point index.

Equality elimination retains the entire original metric, connection,
differential and curvature cache. The target admission is the transported
original witness; no point, expression or numeric factory is executed.
-/
def cast {target : Point Rational} (values : Values expressions point admitted) (same : point = target) :
    Values expressions target (same ▸ admitted) := by
  cases same
  exact values

/-- Point-index transport retains the complete original numeric chain, with only its dependent index changed. -/
theorem cast_original {target : Point Rational} (values : Values expressions point admitted) (same : point = target) :
    HEq (values.cast same) values := by
  cases same
  rfl

/-- The transported original curvature chain reads its same retained Gaussian scalar. -/
theorem cast_gaussian {target : Point Rational} (values : Values expressions point admitted) (same : point = target) :
    (values.cast same).curvature.gaussian = values.curvature.gaussian := by
  cases same
  rfl

end Values

end Purelib.Geometry.Plane.Metric.Curvature
