module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.AreaComparison

/-! Ordinary-import checks of both original source-bank box owners. -/

namespace TestPurelib.RationalFunctions.MappedBoxSewing.AreaComparison

open Purelib.Examples.RationalFunctions.MappedBoxSewing.AreaComparison
open Purelib.Examples.RationalFunctions.MappedBoxSewing
open Purelib.Geometry.Plane.Metric.Curvature.Values
open Purelib.Integration

example : (physical 0).bank.samples.map Area.Sample.box = [box] := physical_boxes 0
example : (physical 1).bank.samples.map Area.Sample.box = [box] := physical_boxes 1

example (request : CertifiedProgram.Request) := prepared_sample 0 request
example (request : CertifiedProgram.Request) := prepared_sample 1 request
example : areaOutputs.get 0 = (areaPrograms.get 0).output := area_output_original 0
example : areaOutputs.get 1 = (areaPrograms.get 1).output := area_output_original 1

example := model_payment 0
example := model_payment 1
example := physical_payment 0
example := physical_payment 1
example : sourceTable 0 = tables 0 (sourcePrepared 0).index := sourceTable_original 0
example : sourceTable 1 = tables 1 (sourcePrepared 1).index := sourceTable_original 1
example := prepared_sample_moments 0
example := prepared_sample_moments 1
example := output_signed_error 0
example := output_signed_error 1
example := output_observation_signed_error 0
example := output_observation_signed_error 1

end TestPurelib.RationalFunctions.MappedBoxSewing.AreaComparison
