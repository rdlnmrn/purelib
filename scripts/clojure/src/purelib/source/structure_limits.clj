(ns purelib.source.structure-limits
  "Ratcheted size and shape limits for Lean `structure`s, `inductive` constructors,
  SoA parallel-field families, `*_original` parent-copying witnesses, uncached `(x, x_eq)` pairs,
  `variable` telescopes, wide declarations, `extends` clauses, and nested `Sigma`/wide `Prod`
  type aliases, with stale-ratchet enforcement."
  (:require [clojure.string :as str]
            [purelib.source.facts :as facts]
            [purelib.source.text :as s]
            [purelib.validation :refer [require!]]))

(set! *warn-on-reflection* true)

(def max-structure-fields
  "Default ceiling on fields in a single Lean `structure`."
  8)

(def max-structure-header-binders
  "Default ceiling on header binder names in a single Lean `structure`."
  15)

(def max-extends-parents
  "Default ceiling on parent structures in a `structure ... extends` clause."
  1)

(def max-extends-own-fields
  "Default ceiling on own fields in a `structure` that uses `extends`."
  8)

(def max-soa-parallel-fields
  "Default ceiling on parallel SoA fields in a single `structure` (flags ≥ 3 paired symmetric-prefix stems, ≥ 2 `first`/`second`/`third` stems, or ≥ 4 numbered `*0`..`*3` fields)."
  3)

(def max-original-witness-fields
  "Default ceiling on `*_original`/`*Original` parent-copying witness fields in a single `structure`."
  3)

(def max-uncached-eq-pairs
  "Default ceiling on paired `(x, x_eq/xEq/x_spec)` fields in a single `structure` (prefer `Purelib.Data.Cached`)."
  3)

(def max-decl-binders
  "Default ceiling on explicit/implicit binder names in a `def`/`abbrev`/`theorem`/`lemma` header."
  30)

(def max-inductive-ctor-binders
  "Default ceiling on binder names in a single `inductive` constructor."
  15)

(def max-type-alias-sigmas
  "Default ceiling on `Sigma`/`PSigma` constructors in a type alias RHS (disallows nested `Sigma`)."
  1)

(def max-type-alias-prod-factors
  "Default ceiling on top-level `Prod` (`×`) factors in a type alias RHS (disallows ≥ 4-way `Prod`)."
  3)

(def max-variable-lines
  "Default ceiling on top-level `variable` declarations in a single module."
  50)

(def grandfathered-structures
  "Per-structure field-count ratchets for existing `structure`s in the 9–10-field band (0 entries ≥ 11)."
  {["Purelib/Algebra/Field/Resource/Magnitude.lean" "MagnitudeModel"] 10
   ["Purelib/Algebra/Galois/OrderedExtension.lean" "QuinticThreeRoots"] 10
   ["Purelib/Algebra/Galois/RadicalClosure.lean" "PrimeZetaClosure"] 10
   ["Purelib/Algebra/Galois/SolvableSeries.lean" "FinGroup"] 10
   ["Purelib/Algebra/Galois/SplittingField.lean" "SplittingFieldData"] 10
   ["Purelib/Algebra/Quadratic/Pair/Gaussian/Realization/Sidecar.lean" "Reciprocal"] 10
   ["Purelib/Approximation/Gaussian/Equivalence/Observation.lean" "Request"] 10
   ["Purelib/Approximation/Gaussian/Geometric/Preparation.lean" "PaidLaws"] 10
   ["Purelib/Approximation/Gaussian/Logarithm/Real/Progressive/Dyadic/Name.lean" "ReferenceTransfer"] 10
   ["Purelib/Approximation/Gaussian/Observation/Check.lean" "Attempt"] 10
   ["Purelib/Approximation/Gaussian/Sequence.lean" "ApproximationData"] 10
   ["Purelib/Approximation/Rational/Budget/Spatial.lean" "SpatialBudget"] 10
   ["Purelib/Approximation/Rational/Geometric/Search.lean" "SelectionLaws"] 10
   ["Purelib/Approximation/Request/PairedFloors.lean" "RequestData"] 10
   ["Purelib/Computation/Query/History.lean" "Attempt"] 10
   ["Purelib/Curves/Hyperelliptic/Branches/BranchCutLifts.lean" "SymplecticBasis"] 10
   ["Purelib/Curves/Hyperelliptic/Charts/Reciprocal/Cap/PrimitiveComparison.lean" "Request"] 10
   ["Purelib/Curves/Hyperelliptic/Charts/Reciprocal/Cap/SegmentComparison.lean" "Segment"] 10
   ["Purelib/Curves/Hyperelliptic/Charts/Reciprocal/Disk/ArcSamples.lean" "Sample"] 10
   ["Purelib/Curves/Hyperelliptic/Charts/Reciprocal/Disk/ChartAreaRequest.lean" "Evaluation"] 10
   ["Purelib/Curves/Hyperelliptic/Charts/Reciprocal/Disk/ChartBasisRequest.lean" "Sample"] 10
   ["Purelib/Curves/Hyperelliptic/Charts/Reciprocal/Disk/CommonRibbonFamily.lean" "CommonRibbonRequest"] 10
   ["Purelib/Curves/Hyperelliptic/Charts/Reciprocal/Disk/ParentBasisRestoration.lean" "ParentBasisRestorationAllowance"] 10
   ["Purelib/Curves/Hyperelliptic/Charts/Reciprocal/ReciprocalInnerInverse.lean" "Data"] 10
   ["Purelib/Curves/Hyperelliptic/Charts/Reciprocal/ReciprocalRootNames.lean" "Coefficients"] 10
   ["Purelib/Curves/Hyperelliptic/GaussManin/Connection.lean" "PathAgreement"] 10
   ["Purelib/Curves/Hyperelliptic/GaussManin/Transport.lean" "TransportResult"] 10
   ["Purelib/Curves/Hyperelliptic/Integration/Algebraic/Uniform/Continued.lean" "ContinuedPrimitiveReading"] 10
   ["Purelib/Curves/Hyperelliptic/Integration/Energy/Certificate.lean" "RequestCertificate"] 10
   ["Purelib/Curves/Hyperelliptic/Meshes/Newton/Basis/SurfaceEvaluation.lean" "Evaluation"] 10
   ["Purelib/Curves/Hyperelliptic/Meshes/Newton/Regular/PairedSewing.lean" "PairedSheetRequest"] 10
   ["Purelib/Curves/Hyperelliptic/Meshes/Newton/Regular/RawRequest.lean" "RegularRawRequest"] 10
   ["Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/Cut/PeriodPrimitiveComparison.lean" "RequestedPeriod"] 10
   ["Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/Exterior/Basis/RequestedBlocks.lean" "BlockRequest"] 10
   ["Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/Exterior/FragmentFamilies.lean" "JoinedFragmentFamily"] 10
   ["Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/Exterior/PairedArcFamily.lean" "PairedArcRequest"] 10
   ["Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/Exterior/SourceComparison.lean" "SourceComparison.SourceReferenceEntry"] 10
   ["Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/Face/PairedEdgeRequests.lean" "PairedEdgeRequest"] 10
   ["Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/Fragment/SeamReadings.lean" "ClosedSeams"] 10
   ["Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/Inclusion/HoleSewing.lean" "Request"] 10
   ["Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/Paired/HoleAreaRequests.lean" "HoleAreaRequest"] 10
   ["Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/Paired/WalkAreaRequests.lean" "Realization"] 10
   ["Purelib/Curves/Legendre/Degeneration/Conic/Annulus/Radial/Parameter.lean" "Step"] 10
   ["Purelib/Curves/Legendre/Degeneration/Conic/Annulus/Radial/Parameter/Roots/Sampling.lean" "Pair"] 10
   ["Purelib/Curves/Legendre/Degeneration/Conic/Annulus/Radial/Transport/Spatial/Factors/Segment/Reading.lean" "Reading"] 10
   ["Purelib/Curves/Legendre/Degeneration/Conic/Annulus/Radial/Transport/Spatial/Factors/Segment/Reading/Payment/Fold/Step.lean" "Step"] 10
   ["Purelib/Curves/Legendre/Degeneration/Conic/Annulus/Radial/Transport/Spatial/Factors/Segment/Reading/Payment/Fold/Step/Entry.lean" "Cache"] 10
   ["Purelib/Curves/Legendre/Degeneration/Conic/Annulus/Radial/Transport/Spatial/Parallel/OwnerTrace/Move.lean" "CurvePoint"] 10
   ["Purelib/Curves/Legendre/Degeneration/Coordinates.lean" "CoordinateChannels"] 10
   ["Purelib/Curves/Legendre/GaussManin/Connection.lean" "SafePathAgreement"] 10
   ["Purelib/Curves/Legendre/Paths/AxisSegment/Projection/Window.lean" "OwnerWindow"] 10
   ["Purelib/Curves/Legendre/Periods/Jets/Source/Endpoint.lean" "Endpoint"] 10
   ["Purelib/Curves/Legendre/Periods/Jets/Source/Path/Prepared.lean" "OnNeighborhood"] 10
   ["Purelib/Curves/Legendre/Periods/Jets/Source/Vertices.lean" "Vertex"] 10
   ["Purelib/Curves/Superelliptic/Branches/Collars.lean" "CollarPreparation"] 10
   ["Purelib/Curves/Superelliptic/Branches/MeshBoundary/FibreGrid/Moves/Trace.lean" "Perimeter"] 10
   ["Purelib/Curves/Superelliptic/Charts/Linear/Domain/FanSegment/Window.lean" "Window"] 10
   ["Purelib/Curves/Superelliptic/Charts/Linear/FaceCone/ChartPath.lean" "Piece"] 10
   ["Purelib/Curves/Superelliptic/Infinity/BottomRight/Selection.lean" "BottomRightSelection"] 10
   ["Purelib/Curves/Superelliptic/Infinity/BoundaryPoint/NativeStep.lean" "NativeStep"] 10
   ["Purelib/Curves/Superelliptic/Periods/HigherDegree/AssemblyClocks.lean" "PureSurfaceData"] 10
   ["Purelib/Curves/Superelliptic/Periods/HigherDegree/Energy.lean" "HigherDegreeEnergyPackage"] 10
   ["Purelib/Curves/Superelliptic/Periods/HigherDegree/FreeCutStage.lean" "ClockBoundsPack"] 10
   ["Purelib/Data/CCL/Transducer/Machine/Continuation.lean" "Reading"] 10
   ["Purelib/Data/CCL/Transducer/Machine/History.lean" "Snapshot"] 10
   ["Purelib/Dynamics/Interval/Entropy/SeparatedSet.lean" "RefinedThreeCycle"] 10
   ["Purelib/Dynamics/Interval/RationalMap/PeriodThree.lean" "RationalPeriodicOrbit"] 10
   ["Purelib/Dynamics/Interval/Sharkovsky/PermGraph.lean" "ShortestReturnCycle"] 10
   ["Purelib/Dynamics/Interval/Stability/Persistence.lean" "PersistedOrbit"] 10
   ["Purelib/Dynamics/Rational/PiecewiseAffine.lean" "PiecewiseLiYorkePair"] 10
   ["Purelib/Dynamics/Rational/QuadraticWindow.lean" "WindowPeriodThreeData"] 10
   ["Purelib/Examples/Geometry/GraphStrip/UnitSquare.lean" "Reading"] 10
   ["Purelib/Examples/Geometry/GraphStrip/UpperEnvelope/Euclidean/Angles.lean" "Angles"] 10
   ["Purelib/Geometry/Conics/Parabola/Basic.lean" "ParabolaPresentationData"] 10
   ["Purelib/Geometry/Plane/Metric/Connection/Geodesic/Source.lean" "ChartedCurveJets"] 10
   ["Purelib/Geometry/Rational/Box/Polynomial/Tagged/Clip/ContactSweep/PivotCutKeptWallFan.lean" "Fan"] 10
   ["Purelib/Geometry/Rational/Plane/Turn/Path/Winding/Comparison.lean" "Reflected"] 10
   ["Purelib/Geometry/Rational/Plane/Turn/Path/Winding/Segment/HalfPlane.lean" "RaySquare"] 10
   ["Purelib/Geometry/Space/Sphere/Stereographic/Sector/Grid/MixedLeaf.lean" "MixedCell"] 10
   ["Purelib/Geometry/Surfaces/Implicit/Graph/AmbientTrim/Connection/AngularFrameChordCell.lean" "Observation"] 10
   ["Purelib/Geometry/Surfaces/Implicit/Graph/Patch/Overlap/Boundary/Envelope.lean" "Subedge"] 10
   ["Purelib/Geometry/Surfaces/Implicit/Mesh/Section/Curvature/Observation.lean" "Sample"] 10
   ["Purelib/Geometry/Surfaces/Implicit/Mesh/Section/CurvatureReading/TargetClipping.lean" "ProjectedRow"] 10
   ["Purelib/Geometry/Surfaces/Implicit/Mesh/Section/Lift.lean" "CrossingSample"] 10
   ["Purelib/Geometry/Surfaces/Implicit/Mesh/Section/Transfer/Repair.lean" "RightFacetFailure"] 10
   ["Purelib/Geometry/Surfaces/Triangulation/Atlas/Vertex/Source.lean" "OpenGeometry"] 10
   ["Purelib/Geometry/Surfaces/Triangulation/Turning/Path/Source.lean" "CornerExcess"] 10
   ["Purelib/Geometry/Surfaces/Triangulation/Turning/Path/Source.lean" "GreenMesh"] 10
   ["Purelib/Geometry/Surfaces/Triangulation/Turning/Path/Source.lean" "RayCover"] 10
   ["Purelib/Geometry/Surfaces/Triangulation/Turning/Path/Source.lean" "RayNormalization"] 10
   ["Purelib/Geometry/Triangles/InteriorPoint/Overlap.lean" "SharedPoint"] 10
   ["Purelib/Geometry/Triangles/NonNull/Basic.lean" "NonNullTriangle"] 10
   ["Purelib/Geometry/Triangles/Reflection/Circumcircle/FiniteRegion.lean" "ReflectionTriangleData"] 10
   ["Purelib/Integration/Cell/Controller.lean" "RefiningController"] 10
   ["Purelib/Integration/Cell/Numerical.lean" "NumericalPoint"] 10
   ["Purelib/Integration/Path/Primitive/Algebraic/Path.lean" "EdgeAdmission"] 10
   ["Purelib/Integration/Path/Primitive/Cells.lean" "Models"] 10
   ["Purelib/LinearAlgebra/SpectralFlow/Branches/Rellich.lean" "CollisionBandAgreement"] 10
   ["Purelib/LinearAlgebra/SpectralFlow/Computation.lean" "SingularJoinResolution"] 10
   ["Purelib/LinearAlgebra/SpectralFlow/Crossings/Search.lean" "SchurReduction"] 10
   ["Purelib/NumberTheory/Approximation/Dirichlet/Critical/CCL/History.lean" "Initialization"] 10
   ["Purelib/Polynomial/Laurent/Crossing/Basic.lean" "CrossingAnnulus"] 10
   ["Purelib/Polynomial/Laurent/Crossing/HigherOrder.lean" "HigherOrderAnnulus"] 10
   ["Purelib/Polynomial/Laurent/Matrix/Recurrence.lean" "InsideFactorization"] 10
   ["Purelib/Polynomial/Laurent/WienerHopf.lean" "InsideFactor"] 10
   ["Purelib/Polynomial/Recurrence/Mode/Inverse.lean" "InverseRequest"] 10
   ["Purelib/Polynomial/Recurrence/Mode/Reading/Selected.lean" "Entry"] 10
   ["Purelib/RationalFunctions/Curve/Canonical/Line/Radial/Diamond/Source/Primitive/Path/Observation.lean" "Normalized"] 10
   ["Purelib/RationalFunctions/Curve/Logarithm/Radius/Finished/Construction.lean" "CanonicalEndpointData"] 10
   ["Purelib/RationalFunctions/Curve/Logarithm/Radius/Finished/Construction.lean" "CanonicalMatrixData"] 10
   ["Purelib/RationalFunctions/Curve/Logarithm/Radius/Finished/Construction.lean" "CanonicalProgramData"] 10
   ["Purelib/RationalFunctions/Curve/Logarithm/Radius/Finished/Construction.lean" "CoverNormData"] 10
   ["Purelib/RationalFunctions/Curve/Logarithm/Radius/Finished/Construction.lean" "RadiusEndpointData"] 10
   ["Purelib/RationalFunctions/Curve/Logarithm/Radius/Finished/Construction.lean" "RadiusRangeData"] 10
   ["Purelib/RationalFunctions/Curve/Logarithm/Radius/Finished/Construction.lean" "RadiusTraceData"] 10
   ["Purelib/RationalFunctions/Curve/Logarithm/Radius/Finished/Construction.lean" "StageCellData"] 10
   ["Purelib/RationalFunctions/Curve/Logarithm/Radius/Finished/Construction.lean" "WordCoverBundle"] 10
   ["Purelib/RationalFunctions/Curve/Logarithm/Radius/Finished/Construction.lean" "WordIntegralData"] 10
   ["Purelib/RationalFunctions/Curve/Logarithm/Source/Reading.lean" "IntegralTransferWitness"] 10
   ["Purelib/RationalFunctions/Curve/Logarithm/Source/Reading.lean" "LoopSumWitness"] 10
   ["Purelib/RationalFunctions/Curve/Turning/HalfPlane.lean" "SegmentOccurrenceCharts"] 10
   ["Purelib/Riemann/Branches/NewtonCutPrimitiveArea.lean" "CutComparison"] 10
   ["Purelib/Riemann/Integration/PreparedDirectDyadicRefinements/Blocks.lean" "LocalBlock"] 10
   ["Purelib/Riemann/Meshes/RectangularObservationMesh.lean" "ObservationMesh"] 10
   ["Purelib/Riemann/Normalization/ContinuedInverseRoot/Primitive/Comparison.lean" "Comparison"] 10
   ["Purelib/Riemann/Paths/OwnerTracePath/Between/Readings.lean" "Read"] 10
   ["Purelib/Riemann/Paths/RectangularSegmentSplitting.lean" "SegmentPiece"] 10
   ["Purelib/Riemann/Readings/CurveRawRequest.lean" "AutomaticOddRaw"] 10
   ["Purelib/Riemann/RootContinuation/CoherentRoot.lean" "CertifiedName"] 10
   ["Purelib/Riemann/RootContinuation/CoherentRoot/Chamber/Interior.lean" "InteriorStep"] 10
   ["Purelib/Riemann/RootContinuation/CoherentRoot/PairSeparation.lean" "SeparationSide"] 10
   ["Purelib/Riemann/RootContinuation/CoherentRoot/Refinement.lean" "Refinement"] 10
   ["Purelib/Riemann/RootContinuation/NewtonAutomaticRegularRaw.lean" "AutomaticRegularRaw"] 10
   ["Purelib/Riemann/RootContinuation/PreparedNewtonBandSamples.lean" "PreparedBandSelection"] 10
   ["Purelib/Riemann/Topology/NewtonPhysicalSurfaceSchedule.lean" "PhysicalSurfaceSchedule"] 10
   ["Purelib/RootIsolation/Exact/Basic.lean" "Output"] 10
   ["Purelib/RootIsolation/Multiplicity/Circle/Roots/Reading/Modes.lean" "Modes"] 10
   ["Purelib/RootIsolation/Newton/Search/Trace.lean" "Rejected"] 10
   ["Purelib/RootIsolation/Progressive/Braid/Projected/DirectionChange/Triple.lean" "TripleTie"] 10
   ["Purelib/RootIsolation/SquareRoot/Replay/BoundedPreparedSourceReplay.lean" "PendingMoves"] 10
   ["Purelib/RootIsolation/Track/CCL/Sample/Basic.lean" "Request"] 10
   ["Purelib/RootIsolation/Track/Inverse/Target.lean" "TargetJet"] 10
   ["Purelib/Topology/Knot/Invariants/KauffmanBracket/Orbits.lean" "OrbitBridge"] 10
   ["Purelib/Topology/Surface/Boundary/BoundaryContraction.lean" "BoundaryContraction"] 10
   ["Purelib/Topology/Surface/Cut/ClosedCycles/Spanning/Routes.lean" "WalkSpan"] 10
   ["Purelib/Topology/Surface/Sewing/SewingTree.lean" "SewnPatch"] 10
   ["Purelib/Algebra/Galois/OrderedExtension.lean" "OrderedRootExt"] 9
   ["Purelib/Algebra/Galois/SolvableSeries.lean" "PrimeStep"] 9
   ["Purelib/Algebra/Galois/TragerNorm.lean" "IteratedSplitPartial"] 9
   ["Purelib/Algebra/Galois/TragerNorm.lean" "IteratedSplitWitness"] 9
   ["Purelib/Algebra/Monogenic/Coordinates/Reading/Parameters.lean" "Parameters"] 9
   ["Purelib/Algebra/Radical/Elimination.lean" "EquivalenceLaws"] 9
   ["Purelib/Algebra/Ring/Unit.lean" "Found"] 9
   ["Purelib/Approximation/Gaussian/Acquisition/Expression/Checked/Base.lean" "Reduced"] 9
   ["Purelib/Approximation/Gaussian/Acquisition/Expression/Checked/Geometric.lean" "Inverse"] 9
   ["Purelib/Approximation/Gaussian/Division/Prepared/Factor.lean" "FirstSample"] 9
   ["Purelib/Approximation/Gaussian/Division/Prepared/Sum.lean" "Budgets"] 9
   ["Purelib/Approximation/Gaussian/Equivalence/Observation.lean" "Comparison"] 9
   ["Purelib/Approximation/Gaussian/FractionalAction/Integral/Preparation/Quadratic.lean" "MatrixPreparation"] 9
   ["Purelib/Approximation/Gaussian/FractionalAction/Integral/Rational.lean" "Ready"] 9
   ["Purelib/Approximation/Gaussian/FractionalAction/Integral/Words/Rational.lean" "Stopped"] 9
   ["Purelib/Approximation/Gaussian/Logarithm/Real/Progressive/Dyadic/Name.lean" "LocalProgram"] 9
   ["Purelib/Approximation/Gaussian/Name/Coherent/CCL/Cursor/Comparison.lean" "ScheduleExecution"] 9
   ["Purelib/Approximation/Gaussian/Observation/Cursor/Source.lean" "Occurrence"] 9
   ["Purelib/Approximation/Gaussian/Provenance/Algebraic/Comparison.lean" "Compared"] 9
   ["Purelib/Approximation/Gaussian/Provenance/Algebraic/RealBracket.lean" "RealRootData"] 9
   ["Purelib/Approximation/Gaussian/Provenance/Algebraic/SortThree.lean" "SortedThree"] 9
   ["Purelib/Approximation/Gaussian/Translation/Observation.lean" "ObservationMap"] 9
   ["Purelib/Approximation/Rational/Exceptional/Region.lean" "Modulus"] 9
   ["Purelib/Curves/Hyperelliptic/Charts/Reciprocal/Cap/PreparedArea.lean" "Evaluation"] 9
   ["Purelib/Curves/Hyperelliptic/Charts/Reciprocal/Disk/Basis/CommonConnectorBudget.lean" "BasisCommonConnectorBudget"] 9
   ["Purelib/Curves/Hyperelliptic/Charts/Reciprocal/Disk/Basis/CommonPreparedComparison.lean" "PreparedComparison"] 9
   ["Purelib/Curves/Hyperelliptic/Charts/Reciprocal/Disk/ChartBasisRequest.lean" "RequestedBasisEnergy"] 9
   ["Purelib/Curves/Hyperelliptic/Charts/Reciprocal/Disk/CommonChartBank.lean" "RestorationBudget"] 9
   ["Purelib/Curves/Hyperelliptic/Charts/Reciprocal/Disk/CommonChartRadialJunctions.lean" "RadialJunction"] 9
   ["Purelib/Curves/Hyperelliptic/Charts/Reciprocal/Disk/CommonTotalRequest.lean" "TotalRequest"] 9
   ["Purelib/Curves/Hyperelliptic/Charts/Reciprocal/Disk/JoinedCharts.lean" "Replacement"] 9
   ["Purelib/Curves/Hyperelliptic/Charts/Reciprocal/Disk/JoinedParent.lean" "Evaluation"] 9
   ["Purelib/Curves/Hyperelliptic/Charts/Reciprocal/Disk/PairedPullbackRibbon.lean" "PairedPullbackRequest"] 9
   ["Purelib/Curves/Hyperelliptic/Charts/Reciprocal/Disk/PairedRibbon.lean" "PairedRibbonRequest"] 9
   ["Purelib/Curves/Hyperelliptic/Charts/Reciprocal/Disk/ParentComparison.lean" "Request"] 9
   ["Purelib/Curves/Hyperelliptic/Charts/Reciprocal/Disk/RestoredParentEnergy.lean" "RestoredConnection"] 9
   ["Purelib/Curves/Hyperelliptic/Charts/Reciprocal/Disk/SideComparison.lean" "Evaluation"] 9
   ["Purelib/Curves/Hyperelliptic/Charts/Reciprocal/Disk/SideComparison.lean" "Request"] 9
   ["Purelib/Curves/Hyperelliptic/Charts/Reciprocal/Disk/VertexPaths.lean" "Segment"] 9
   ["Purelib/Curves/Hyperelliptic/Charts/Reciprocal/ReciprocalPaddedInverse.lean" "UniformBounds"] 9
   ["Purelib/Curves/Hyperelliptic/Charts/Reciprocal/ReciprocalRootNames.lean" "ScaledRoot"] 9
   ["Purelib/Curves/Hyperelliptic/Differentials/OddPower/Derivative/Taylor/Observation.lean" "Expansion"] 9
   ["Purelib/Curves/Hyperelliptic/Integration/Energy/Certificate.lean" "UnnormalizedRequestCertificate"] 9
   ["Purelib/Curves/Hyperelliptic/Integration/Energy/Prepared.lean" "PreparedEnergy.SurfaceCell"] 9
   ["Purelib/Curves/Hyperelliptic/Integration/Observation/UniformPreparedMesh.lean" "CoveredSegment"] 9
   ["Purelib/Curves/Hyperelliptic/Meshes/Newton/Regular/Sewing.lean" "SheetRequest"] 9
   ["Purelib/Curves/Hyperelliptic/Meshes/Newton/Surface/FaceDefectRequest.lean" "FaceDefectRequest"] 9
   ["Purelib/Curves/Hyperelliptic/Meshes/Newton/TerminalExteriorBudget.lean" "TerminalExteriorBudget"] 9
   ["Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/BasedHoleStemRequest.lean" "PairedStemRequest"] 9
   ["Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/BoundaryContacts.lean" "BoundaryContactPreparations"] 9
   ["Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/Exterior/Basis/PhysicalRunBank.lean" "PhysicalRunBank"] 9
   ["Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/Exterior/Basis/Preparation.lean" "CommonBasisRequest"] 9
   ["Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/Exterior/Basis/RootSourceSchedule.lean" "RootSourceSchedule"] 9
   ["Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/Exterior/Basis/SurfaceEnergy.lean" "Acquisition"] 9
   ["Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/Exterior/CapBilinear.lean" "PairedRequest"] 9
   ["Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/Exterior/EnergyEndAssembly.lean" "EnergyRootRequest"] 9
   ["Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/Exterior/FamilyBounds.lean" "PreOwnerBounds"] 9
   ["Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/Exterior/SurfaceOccurrences.lean" "SurfaceOccurrence"] 9
   ["Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/Face/CommonMeshes.lean" "AcquisitionInputs"] 9
   ["Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/Face/ContactRequests.lean" "ContactBudget"] 9
   ["Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/Face/RequestedFragments.lean" "RequestedFragments"] 9
   ["Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/Fragment/LiftedEdges.lean" "LiftedSide"] 9
   ["Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/Inclusion/CellRows/PointCorners.lean" "CellLift"] 9
   ["Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/Inclusion/PairedHoleSewing.lean" "PairedRequest"] 9
   ["Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/OrderedBranchCircuits.lean" "OrderedBranches"] 9
   ["Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/Paired/StemAreaRequests.lean" "StemAreaRequest"] 9
   ["Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/Paired/StemRequests.lean" "Paired.StemRequests.StemRequest"] 9
   ["Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/Paired/SurfacePeriods.lean" "SurfaceRequest"] 9
   ["Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/PreparedFragmentCells.lean" "PrimitiveFragmentCell"] 9
   ["Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/Readings/SourceChartComparison.lean" "MixedReadings"] 9
   ["Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/Readings/ValueHoleRequests.lean" "ValueHoleAreaRequest"] 9
   ["Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/Readings/ValueStemRequests.lean" "ValueStemAreaRequest"] 9
   ["Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/Readings/ValueStemRequests.lean" "ValueStemRequest"] 9
   ["Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/Readings/ValueWalkAreaRequests.lean" "Realization"] 9
   ["Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/RegularExteriorRequest.lean" "ExteriorBoundaryRequest"] 9
   ["Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/RequestedStandardPeriods.lean" "RequestedPreparation"] 9
   ["Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/Standard/BoundaryReadings.lean" "StandardBoundaryReadings"] 9
   ["Purelib/Curves/Hyperelliptic/Meshes/PuncturedGrid/Standard/FamilyReadings.lean" "FamilyReadings"] 9
   ["Purelib/Curves/Hyperelliptic/Preparation/Path/RootBounds.lean" "RootBounds"] 9
   ["Purelib/Curves/Legendre/Degeneration/Conic/Annulus/Radial/Differential/Cells.lean" "Model"] 9
   ["Purelib/Curves/Legendre/Degeneration/Conic/Annulus/Radial/Transport.lean" "Data"] 9
   ["Purelib/Curves/Legendre/Degeneration/Conic/Annulus/Waist/Differential/Bounds.lean" "DataLaws"] 9
   ["Purelib/Curves/Legendre/Paths/SafePath/Connection/Rectangle/Homotopy.lean" "RectangularMove"] 9
   ["Purelib/Curves/Legendre/Periods/Jets/Models.lean" "SharedLaws"] 9
   ["Purelib/Curves/Legendre/Periods/Jets/Source.lean" "Cache"] 9
   ["Purelib/Curves/Legendre/Periods/Jets/Source/Endpoint.lean" "EndpointRequests"] 9
   ["Purelib/Curves/Legendre/Periods/Jets/Source/Integrands.lean" "IntegrandRequests"] 9
   ["Purelib/Curves/Legendre/Periods/Jets/Source/Path/Covered/Stage.lean" "StageAttempt"] 9
   ["Purelib/Curves/Legendre/Periods/Jets/Source/Path/Prepared/Crop.lean" "Crop"] 9
   ["Purelib/Curves/Legendre/Periods/Jets/Source/Path/Prepared/ShiftedAcquisition/Linked.lean" "Linked"] 9
   ["Purelib/Curves/Legendre/Periods/Jets/Source/Primitives.lean" "PrimitiveModelsLaws"] 9
   ["Purelib/Curves/Legendre/Periods/Jets/Variation/Point/Range.lean" "Range"] 9
   ["Purelib/Curves/Legendre/PicardLefschetz.lean" "LegendreLocalPatch"] 9
   ["Purelib/Curves/Superelliptic/Infinity/BottomRight/Column/Fibres.lean" "AtSource"] 9
   ["Purelib/Curves/Superelliptic/Infinity/Boundary/Grid.lean" "BoundaryGrid"] 9
   ["Purelib/Curves/Superelliptic/Infinity/Reciprocal/Preparation.lean" "ReciprocalPreparation"] 9
   ["Purelib/Curves/Superelliptic/Periods/HigherDegree/BaseContext.lean" "BaseContext"] 9
   ["Purelib/Curves/Superelliptic/Periods/HigherDegree/SurfaceBase.lean" "PreparedBase"] 9
   ["Purelib/Data/CCL/Encoding/Cylinder/Process.lean" "PrefixFamilyProcess"] 9
   ["Purelib/Data/CCL/Encoding/Prefix/Enclosure.lean" "Enclosure"] 9
   ["Purelib/Data/CCL/Transducer/Machine/Code.lean" "Description"] 9
   ["Purelib/Data/CCL/Transducer/Machine/Transition.lean" "Predecessor"] 9
   ["Purelib/Data/Sign/CauchyIndex/EventProduct.lean" "EndpointProductAdmissible"] 9
   ["Purelib/Dynamics/Interval/AlgebraicCoeff/PeriodThree.lean" "QuadPeriodicOrbit"] 9
   ["Purelib/Dynamics/Interval/EndpointCover.lean" "IntervalWithin"] 9
   ["Purelib/Dynamics/Interval/PeriodicOrbit.lean" "PeriodicOrbit"] 9
   ["Purelib/Dynamics/Interval/Stability/Persistence.lean" "MonotoneReturnBracket"] 9
   ["Purelib/Dynamics/Rational/QuadraticWindow.lean" "PreimageA"] 9
   ["Purelib/Dynamics/Rational/QuadraticWindow.lean" "PreimageB"] 9
   ["Purelib/Dynamics/Rational/QuadraticWindow.lean" "WindowPeriodicOrbit"] 9
   ["Purelib/Dynamics/Rational/RationalMap.lean" "RatMapThreeCover"] 9
   ["Purelib/Examples/Geometry/Sphere/Reference/Curved/Phi/Cells.lean" "InnerChord"] 9
   ["Purelib/Examples/Geometry/Sphere/Reference/Curved/Phi/Cells.lean" "InnerReverse"] 9
   ["Purelib/Geometry/Plane/Metric/Connection/Geodesic/Source.lean" "PointContext"] 9
   ["Purelib/Geometry/Plane/Metric/Connection/Scaled/FrameChange/Curve.lean" "Relative"] 9
   ["Purelib/Geometry/Plane/Metric/Connection/Scaled/Integral/Area.lean" "Cell"] 9
   ["Purelib/Geometry/Plane/Metric/Connection/Scaled/Integral/Area.lean" "PointJets"] 9
   ["Purelib/Geometry/Plane/Metric/Connection/Scaled/Integral/Area/FrameChange.lean" "SideResult"] 9
   ["Purelib/Geometry/Plane/Metric/Connection/Transport/Step.lean" "Values"] 9
   ["Purelib/Geometry/Rational/Box/Band/Basic.lean" "BandBox"] 9
   ["Purelib/Geometry/Rational/Plane/Turn/Path/Expression.lean" "HornerSource"] 9
   ["Purelib/Geometry/Rotations/Ternary/Reflection.lean" "DisplacementReflectionReduction"] 9
   ["Purelib/Geometry/Rotations/Ternary/Split/Parabolic.lean" "ParabolicCertificate"] 9
   ["Purelib/Geometry/Surfaces/Atlas/GraphStrip/Slabs/Euler/Chain/PeriodGreen.lean" "PeriodGreenBounds"] 9
   ["Purelib/Geometry/Surfaces/Atlas/GraphStrip/Slabs/Euler/Chain/PeriodReading.lean" "PeriodEulerSamples"] 9
   ["Purelib/Geometry/Surfaces/Implicit/Centered.lean" "CenteredModel"] 9
   ["Purelib/Geometry/Surfaces/Implicit/Curvature/Area.lean" "Bank"] 9
   ["Purelib/Geometry/Surfaces/Implicit/Curvature/Area/Patch/Trim.lean" "AreaLeaf"] 9
   ["Purelib/Geometry/Surfaces/Implicit/GaussMap/Preimages.lean" "SignedPreimage"] 9
   ["Purelib/Geometry/Surfaces/Implicit/Graph/Patch/Neighborhood/Section.lean" "Anchor"] 9
   ["Purelib/Geometry/Surfaces/Implicit/Graph/Patch/Trim/Boundary/Quadrature.lean" "Sample"] 9
   ["Purelib/Geometry/Surfaces/Implicit/Graph/Patch/Trim/Endpoint/Face.lean" "FaceEndpoint"] 9
   ["Purelib/Geometry/Surfaces/Implicit/Mesh/Section/CurvatureObservation/GraphInspection.lean" "GraphReference"] 9
   ["Purelib/Geometry/Surfaces/Implicit/Mesh/Transition/Resolution.lean" "ResolvedRoundTrip"] 9
   ["Purelib/Geometry/Surfaces/Implicit/Tetrahedron/Partition/HomotopyMeshChainOriginal.lean" "HomotopyComparison"] 9
   ["Purelib/Geometry/Surfaces/Triangulation/Atlas/Stellar.lean" "Mesh"] 9
   ["Purelib/Geometry/Surfaces/Triangulation/Atlas/Stellar/Period/Vertex/Chart.lean" "VertexChart"] 9
   ["Purelib/Geometry/Surfaces/Triangulation/Atlas/Vertex/Source.lean" "CornerReading"] 9
   ["Purelib/Geometry/Surfaces/Triangulation/Turning/CommonParameter/Normalization/Meshes.lean" "Meshes"] 9
   ["Purelib/Geometry/Surfaces/Triangulation/Turning/Expression/Path.lean" "PlanarReference"] 9
   ["Purelib/Geometry/Surfaces/Triangulation/Turning/Path/Source.lean" "RayCoverReadback"] 9
   ["Purelib/Geometry/Surfaces/Triangulation/Turning/Path/Source.lean" "WordPeriod"] 9
   ["Purelib/Geometry/Triangles/BoxRefinement/EdgePairing.lean" "IndexedSeamPair"] 9
   ["Purelib/Geometry/Triangles/BoxRefinement/LineCuts.lean" "DiagonalFlip"] 9
   ["Purelib/Geometry/Triangles/BoxRefinement/LineCuts.lean" "Parameters"] 9
   ["Purelib/Geometry/Triangles/ClippedTriangle/Planar/ContainedBoundaryArea.lean" "BoundaryBanks"] 9
   ["Purelib/Geometry/Triangles/Metric/Sector.lean" "Common"] 9
   ["Purelib/Integration/Algebraic/SquareFactor/CellModels.lean" "Model"] 9
   ["Purelib/Integration/Algebraic/SquareFactor/UniformRefinement.lean" "Refined"] 9
   ["Purelib/Integration/Budget/Trace/Restoration.lean" "BasisCommonRestorationAllowance"] 9
   ["Purelib/Integration/Exponential/Program/Source/Observation/Runner/Numerical.lean" "Result"] 9
   ["Purelib/Integration/Exponential/Program/Source/Observation/Runner/Numerical/HistoryRetry.lean" "CommonRequest"] 9
   ["Purelib/Integration/Polynomial/Gaussian/Cell/Spatial.lean" "Pullback"] 9
   ["Purelib/Integration/Program/Gaussian/CCL/Replay/Observation/Contract.lean" "Contract"] 9
   ["Purelib/LinearAlgebra/Coordinates3/Matrix.lean" "Matrix3"] 9
   ["Purelib/LinearAlgebra/SpectralFlow/Branches/Subspace.lean" "SimpleEigenpair"] 9
   ["Purelib/LinearAlgebra/SpectralFlow/Clusters/EventCandidate/Source.lean" "EventCandidateSource"] 9
   ["Purelib/LinearAlgebra/SpectralFlow/Crossings/HigherOrder.lean" "IsolatedCrossing"] 9
   ["Purelib/LinearAlgebra/SpectralFlow/Crossings/Inventory.lean" "JoinCrossingSide"] 9
   ["Purelib/LinearAlgebra/Symplectic/Lagrangian.lean" "LagrangianPiece"] 9
   ["Purelib/NumberTheory/Approximation/Best/Consecutive/RepeatedIndex.lean" "NormalizedCylinderData"] 9
   ["Purelib/Polynomial/Approximation/Gaussian/Arithmetic.lean" "Arithmetic"] 9
   ["Purelib/Polynomial/Approximation/Gaussian/Residual/Coprime.lean" "CoprimePreparation"] 9
   ["Purelib/Polynomial/Approximation/Gaussian/Residual/Factor.lean" "FactorResidual"] 9
   ["Purelib/Polynomial/Approximation/Resource/Certificate.lean" "StageTwoInput"] 9
   ["Purelib/Polynomial/Dense/GCD.lean" "BezoutResult"] 9
   ["Purelib/Polynomial/Dense/Gaussian/Coprime/Basic.lean" "CoprimeCertificate"] 9
   ["Purelib/Polynomial/Dense/Gaussian/Newton/Box/Majorants.lean" "ExtractionMajorants"] 9
   ["Purelib/Polynomial/Dense/Gaussian/Squarefree/RootCofactor.lean" "RootCofactor"] 9
   ["Purelib/Polynomial/Dense/Rational/Pair/HermiteNormalForm.lean" "HermitePeel"] 9
   ["Purelib/Polynomial/Dense/Roots/Tower/Reading/Sources/Radial.lean" "RadialLaws"] 9
   ["Purelib/Polynomial/Dense/Roots/Word/Selection.lean" "Selection"] 9
   ["Purelib/Polynomial/Geometry/Grid/WindowCircuitOrder.lean" "CircuitOrder"] 9
   ["Purelib/Polynomial/Laurent/Toeplitz/Forced.lean" "AffineSolutionSpace"] 9
   ["Purelib/Polynomial/Multivariate/Gaussian/Division.lean" "DivisionAt"] 9
   ["Purelib/Polynomial/Multivariate/Gaussian/Inverse.lean" "CoprimeInverse"] 9
   ["Purelib/Polynomial/Recurrence/Boundary/Constant.lean" "Constant"] 9
   ["Purelib/Polynomial/Recurrence/Mode/Hermite/Recovery.lean" "Window"] 9
   ["Purelib/RationalFunctions/Ascending/Rational/Bounds/Interval.lean" "ReducedFloor"] 9
   ["Purelib/RationalFunctions/Ascending/Rational/Bounds/Secant.lean" "SecantAttempt"] 9
   ["Purelib/RationalFunctions/Ascending/Rational/Primitive/Pole.lean" "Counterexample"] 9
   ["Purelib/RationalFunctions/Ascending/Rational/Primitive/Pole.lean" "Pole"] 9
   ["Purelib/RationalFunctions/Curve/Canonical/Line/Radial/Diamond/Source/Endpoint/Product/Output.lean" "Cells"] 9
   ["Purelib/RationalFunctions/Curve/Canonical/Line/Radial/Diamond/Source/Parameter.lean" "Prefix"] 9
   ["Purelib/RationalFunctions/Curve/Logarithm/Radius/Finished/Construction.lean" "CanonicalFoldLawData"] 9
   ["Purelib/RationalFunctions/Curve/Logarithm/Radius/Finished/Construction.lean" "CanonicalScanData"] 9
   ["Purelib/RationalFunctions/Curve/Logarithm/Radius/Finished/Construction.lean" "CoverBankData"] 9
   ["Purelib/RationalFunctions/Curve/Logarithm/Radius/Finished/Construction.lean" "RadiusKernelData"] 9
   ["Purelib/RationalFunctions/Curve/Logarithm/Radius/Finished/Construction.lean" "RadiusNormData"] 9
   ["Purelib/RationalFunctions/Curve/Logarithm/Radius/Finished/Construction.lean" "RadiusPaymentData"] 9
   ["Purelib/RationalFunctions/Curve/Logarithm/Radius/Finished/Construction.lean" "StageGeometryBundle"] 9
   ["Purelib/RationalFunctions/Curve/Logarithm/Radius/Finished/Construction.lean" "StageRadialBankData"] 9
   ["Purelib/RationalFunctions/Curve/Logarithm/Radius/Finished/Construction.lean" "WordBaseData"] 9
   ["Purelib/RationalFunctions/Curve/Logarithm/Source.lean" "PathFinishWitness"] 9
   ["Purelib/RationalFunctions/Curve/Logarithm/Source.lean" "UnitObservationWitness"] 9
   ["Purelib/RationalFunctions/Curve/Logarithm/Source.lean" "UnitZeroWitness"] 9
   ["Purelib/RationalFunctions/Curve/Logarithm/Source/Reading.lean" "LoopKernelWitness"] 9
   ["Purelib/RationalFunctions/Curve/Logarithm/Source/Reading.lean" "LoopObservationWitness"] 9
   ["Purelib/RationalFunctions/Curve/Logarithm/Source/Reading.lean" "PositiveIntervalData"] 9
   ["Purelib/RationalFunctions/Curve/Logarithm/Source/Reading.lean" "PositiveLocalData"] 9
   ["Purelib/RationalFunctions/Curve/Logarithm/Source/Reading.lean" "PositiveLogNameData"] 9
   ["Purelib/RationalFunctions/Curve/Logarithm/Source/Reading.lean" "StationaryScanWitness"] 9
   ["Purelib/RationalFunctions/Curve/Logarithm/Source/Reading.lean" "StationaryWordWitness"] 9
   ["Purelib/RationalFunctions/Curve/Turning/HalfPlane.lean" "SegmentIntervalSlice"] 9
   ["Purelib/RationalFunctions/Curve/Turning/HalfPlane/Canonical.lean" "WordFoldOutputs"] 9
   ["Purelib/RationalFunctions/Curve/Turning/HalfPlane/Sources.lean" "Laws"] 9
   ["Purelib/RationalFunctions/Curve/Turning/HalfPlane/Sources/Cover/Chords.lean" "Chords"] 9
   ["Purelib/Riemann/Branches/NewtonPairedCutRequests.lean" "PairedCutRequest"] 9
   ["Purelib/Riemann/Branches/PreparedSheetContinuationCore.lean" "ExactAmbientAdvanceCache"] 9
   ["Purelib/Riemann/Integration/PreparedRefinementProgramCore.lean" "Schedule"] 9
   ["Purelib/Riemann/Normalization/ContinuedInverseRoot/Primitive/Request.lean" "PrimitiveRootLaws"] 9
   ["Purelib/Riemann/Normalization/OwnerSeededInverseRoot.lean" "SeededNeighborhood"] 9
   ["Purelib/Riemann/Normalization/ReciprocalDiskCommonSourceCharts.lean" "Evaluation.RestoredChart"] 9
   ["Purelib/Riemann/Paths/OwnerTracePath/Primitive/Payment/Retained.lean" "Payment"] 9
   ["Purelib/Riemann/Paths/OwnerTraceReadings.lean" "ApproximationTail"] 9
   ["Purelib/Riemann/Paths/PreparedPathTrace.lean" "TracedSegment"] 9
   ["Purelib/Riemann/Periods/FastStandardCycles.lean" "CertifiedOmegaBall"] 9
   ["Purelib/Riemann/Periods/FastStandardCycles.lean" "TourBankCert"] 9
   ["Purelib/Riemann/Periods/NewtonRequestedPairedPeriods.lean" "NewtonPeriodRequest"] 9
   ["Purelib/Riemann/Readings/PreparedPrimitiveRequests.lean" "Request"] 9
   ["Purelib/Riemann/Readings/PrimitiveTriangleEnergy.lean" "TriangleProductBudget"] 9
   ["Purelib/Riemann/RootContinuation/CoherentRoot/Chamber/Interior.lean" "Handoffs"] 9
   ["Purelib/Riemann/RootContinuation/CoherentRoot/FactorRegion/Assignment.lean" "Assignment"] 9
   ["Purelib/Riemann/RootContinuation/CoherentRoot/Localization.lean" "Preparation"] 9
   ["Purelib/Riemann/RootContinuation/FixedRootBoxPath/Preparation.lean" "Step"] 9
   ["Purelib/Riemann/RootContinuation/NewtonCanonicalMatrixRequest.lean" "CanonicalMatrixEntry"] 9
   ["Purelib/Riemann/RootContinuation/PreparedNewtonBandSamples.lean" "PreparedBandRequest"] 9
   ["Purelib/Riemann/RootContinuation/RootRadialEnergy.lean" "PolynomialSample"] 9
   ["Purelib/Riemann/Topology/PreparedCycleBankReplay.lean" "BridgeInput"] 9
   ["Purelib/RootIsolation/Multiplicity/Circle/Roots/Reading/Exact.lean" "ExactLaws"] 9
   ["Purelib/RootIsolation/Newton/Restart/Seed/Basic.lean" "Seed"] 9
   ["Purelib/RootIsolation/Power/Mesh.lean" "Mesh"] 9
   ["Purelib/RootIsolation/Progressive/Braid/Projected/DirectionChange/Collar/Exchange/Rank.lean" "Ranked"] 9
   ["Purelib/RootIsolation/Progressive/Braid/Projected/DirectionChange/Triple/Collar.lean" "FrameTriple.PhaseResolution"] 9
   ["Purelib/RootIsolation/Progressive/Power/Traversal/Head.lean" "PointNeighborStarts"] 9
   ["Purelib/RootIsolation/Roots/CCL/Terminal/Basic.lean" "NonzeroTerminal"] 9
   ["Purelib/Topology/Chern/BulkBoundary/HalfPlaneFlow.lean" "HalfPlaneZeroMode"] 9
   ["Purelib/Topology/Knot/Diagram/Reidemeister.lean" "R3ConfigLaws"] 9
   ["Purelib/Topology/Knot/Invariants/KauffmanBracket/LocalTangle.lean" "LocalTangleCert"] 9
   ["Purelib/Topology/Knot/Spatial/RationalGeometry.lean" "SegmentTrianglePlaneSep"] 9
   ["Purelib/Topology/Surface/Boundary/BoundaryCaps/Attachment.lean" "Attachment"] 9
   ["Purelib/Topology/Surface/BoundaryCaps/AttachmentFamily.lean" "FamilyPreparation"] 9
   ["TestPurelib/Approximation/Gaussian/Logarithm/LinePath.lean" "PreviousCache"] 9
   ["scripts/checkpoint/Integration.lean" "ReceiptData"] 9})

(def grandfathered-structure-headers
  "Per-structure header-binder ratchets for existing `structure`s above `max-structure-header-binders`."
  {})

(def grandfathered-extends-fields
  "Per-structure own-field ratchets for existing `structure ... extends` above `max-extends-own-fields`."
  {})

(def grandfathered-soa-structures
  "Per-structure parallel SoA field-count ratchets for existing `structure`s above `max-soa-parallel-fields`."
  {})

(def grandfathered-original-witness-structures
  "Per-structure `*_original`/`*Original` witness ratchets above `max-original-witness-fields`."
  {})

(def grandfathered-uncached-eq-structures
  "Per-structure uncached `(x, x_eq/xEq/x_spec)` pair ratchets above `max-uncached-eq-pairs`."
  {})

(def grandfathered-decl-binders
  "Per-declaration binder ratchets for existing declarations above `max-decl-binders`."
  {})

(def grandfathered-inductive-ctors
  "Per-constructor binder ratchets for existing `inductive` constructors above `max-inductive-ctor-binders`."
  {})

(def grandfathered-sigma-aliases
  "Per-alias nested `Sigma`/`PSigma` ratchets above `max-type-alias-sigmas`."
  {})

(def grandfathered-prod-aliases
  "Per-alias wide `Prod` (`×`) ratchets above `max-type-alias-prod-factors`."
  {})

(def grandfathered-variable-files
  "Per-module `variable`-line ratchets for existing modules above `max-variable-lines`."
  {})

(def ^:private struct-header-pattern
  #"^(\s*)(?:@\[[^\]]+\]\s*)*(?:(?:private|public|protected|noncomputable)\s+)*structure\s+([A-Za-z_«][^\s:({\[<]*)")

(def ^:private inductive-header-pattern
  #"^(\s*)(?:@\[[^\]]+\]\s*)*(?:(?:private|public|protected|noncomputable)\s+)*inductive\s+([A-Za-z_«][^\s:({\[<]*)")

(def ^:private inductive-ctor-pattern
  #"^\s*\|\s*([A-Za-z_«][A-Za-z0-9_'!?₀-₉»]*)(?:\b|(?=\s|:|\(|\{|\[|$))(.*)$")

(def ^:private decl-header-pattern
  #"^(\s*)(?:@\[[^\]]+\]\s*)*(?:(?:private|public|protected|noncomputable|unsafe|partial|meta)\s+)*(def|abbrev|theorem|lemma)\s+([A-Za-z_«][^\s:({\[<]*)")

(def ^:private where-word-pattern #"\bwhere\b")
(def ^:private extends-word-pattern #"\bextends\b")
(def ^:private sort-tail-pattern #":\s*(?:Type|Sort|Prop)\b")
(def ^:private type-return-pattern #"^\s*(?:Type|Sort)\b")
(def ^:private sigma-ctor-pattern #"(?:Σ|(?<![A-Za-z0-9_.])(?:PSigma|Sigma)(?![A-Za-z0-9_.]))")

(def ^:private field-start-pattern
  #"^(?:(?:private|protected)\s+)?([A-Za-z_«][A-Za-z0-9_'!?₀-₉»]*)\s*(?::(?!=)|\(|\{|\[|:=)")

(def ^:private ctor-line-pattern #"^(?:(?:private|protected)\s+)?[A-Za-z_«][A-Za-z0-9_'!?₀-₉»]*\s*::")

(def ^:private non-field-keywords
  #{"deriving" "where" "extends" "private" "public" "protected" "end" "section" "namespace"})

(def ^:private variable-line-pattern #"^\s*variable(?:\s+(?!:)|\s*$)")
(def ^:private camel-or-snake-stem-pattern #"^[A-Z_]")
(def ^:private numbered-field-pattern #"^([A-Za-z_][A-Za-z0-9_']*?)([0-9]+)$")

(defn- leading-spaces ^long [^String line]
  (let [n (.length line)]
    (loop [i 0]
      (if (and (< i n) (= \space (.charAt line i)))
        (recur (inc i))
        i))))

(defn- open-delim? [c]
  (or (= c \() (= c \{) (= c \[) (= c \u2983)))

(defn- close-delim? [c]
  (or (= c \)) (= c \}) (= c \]) (= c \u2984)))

(defn- count-top-level-char ^long [^String text ^long target-code]
  (let [n (.length text)]
    (loop [i 0 depth 0 cnt 0]
      (if (>= i n)
        cnt
        (let [c (.charAt text i)]
          (cond
            (and (zero? depth) (== (int c) target-code)) (recur (inc i) depth (inc cnt))
            (open-delim? c) (recur (inc i) (inc depth) cnt)
            (close-delim? c) (recur (inc i) (max 0 (dec depth)) cnt)
            :else (recur (inc i) depth cnt)))))))

(defn- split-at-top-level-colon [^String text]
  (let [n (.length text)]
    (loop [i 0 depth 0]
      (if (>= i n)
        [text nil]
        (let [c (.charAt text i)]
          (cond
            (and (zero? depth) (= c \:))
            (if (and (< (inc i) n) (= \= (.charAt text (inc i))))
              [(subs text 0 i) nil]
              [(subs text 0 i) (subs text (inc i))])
            (open-delim? c) (recur (inc i) (inc depth))
            (close-delim? c) (recur (inc i) (max 0 (dec depth)))
            :else (recur (inc i) depth)))))))

(defn- count-binder-names ^long [^String header]
  (let [n (.length header)]
    (loop [i 0 depth 0 names 0 group-start -1]
      (if (>= i n)
        names
        (let [c (.charAt header i)]
          (cond
            (and (zero? depth) (= c \:)) names
            (open-delim? c)
            (recur (inc i) (inc depth) names (if (zero? depth) i group-start))
            (close-delim? c)
            (let [nd (max 0 (dec depth))]
              (if (and (zero? nd) (>= group-start 0))
                (let [open-c (.charAt header group-start)
                      inner (subs header (inc group-start) i)
                      cnt (long
                            (if (= open-c \[)
                              1
                              (let [[lhs rhs] (split-at-top-level-colon inner)]
                                (if (nil? rhs)
                                  1
                                  (let [trimmed (str/trim ^String lhs)]
                                    (if (str/blank? trimmed) 1 (count (str/split trimmed #"\s+"))))))))]
                  (recur (inc i) nd (+ names cnt) -1))
                (recur (inc i) nd names group-start)))
            :else (recur (inc i) depth names group-start)))))))

(defn- count-extends-parents ^long [^String before-where]
  (if-not (re-find extends-word-pattern before-where)
    0
    (let [ext-part ^String (second (str/split before-where extends-word-pattern 2))
          ext-clean ^String (first (str/split ext-part sort-tail-pattern 2))]
      (inc (count-top-level-char ext-clean (int \,))))))

(defn- prefix-stem [^String pfx ^String field-name]
  (when (and (.startsWith field-name pfx) (> (.length field-name) (.length pfx)))
    (let [tail (.substring field-name (.length pfx))]
      (when (re-find camel-or-snake-stem-pattern tail)
        (if (.startsWith tail "_") (.substring tail 1) tail)))))

(defn- paired-prefix-score ^long [field-names prefixes]
  (let [stem-counts (reduce (fn [acc pfx]
                              (let [stems (into #{} (keep #(prefix-stem pfx %) field-names))]
                                (reduce (fn [m st] (update m st (fnil inc 0))) acc stems)))
                            {} prefixes)
        matched (filter #(>= (long (val %)) 2) stem-counts)
        stem-cnt (count matched)
        total (long (reduce + 0 (map val matched)))]
    (if (and (>= stem-cnt (if (= (count prefixes) 2) 3 2)) (>= total 6))
      total
      0)))

(defn- numbered-family-score ^long [field-names]
  (let [groups (reduce (fn [acc ^String fname]
                         (if-let [[_ base digits] (re-matches numbered-field-pattern fname)]
                           (update acc base (fnil conj #{}) digits)
                           acc))
                       {} field-names)
        best (long (reduce max 0 (map count (vals groups))))]
    (if (>= best 4) best 0)))

(def ^:private symmetric-prefix-families
  [["left" "right"] ["lower" "upper"] ["lo" "hi"] ["num" "den"]
   ["min" "max"] ["source" "target"] ["src" "dst"] ["before" "after"]
   ["inner" "outer"] ["start" "end"] ["prev" "next"] ["head" "tail"]
   ["top" "bottom"] ["old" "new"] ["pos" "neg"] ["re" "im"]
   ["first" "second" "third"]])

(defn soa-parallel-count
  "Count parallel SoA fields in a structure's field-name vector (0 when below threshold)."
  ^long [field-names]
  (long
    (reduce (fn [^long best pfxs]
              (max best (paired-prefix-score field-names pfxs)))
            (numbered-family-score field-names)
            symmetric-prefix-families)))

(defn original-witness-count
  "Count `*_original`/`*Original` parent-copying witness fields in a structure's field-name vector."
  ^long [field-names]
  (long
    (reduce (fn [^long acc ^String fname]
              (if (and (not= fname "original")
                       (or (.endsWith fname "_original")
                           (.endsWith fname "Original")))
                (inc acc)
                acc))
            0 field-names)))

(defn uncached-eq-pair-count
  "Count exact `(x, x_eq/xEq/x_spec)` uncached value+equality pairs in a structure's field-name vector."
  ^long [field-names]
  (let [fset (set field-names)]
    (long
      (reduce (fn [^long acc ^String fname]
                (if (or (contains? fset (str fname "_eq"))
                        (contains? fset (str fname "Eq"))
                        (contains? fset (str fname "_spec")))
                  (inc acc)
                  acc))
              0 field-names))))

(defn inspect-structures
  "Return `{:name :line :fields :field-names :soa-parallel :original-witnesses :uncached-eq-pairs :header-binders :extends-parents}` entries for every `structure`."
  [value]
  (let [analysis (facts/prepare value)
        lines (s/lines (:code analysis))
        raw-lines (s/lines (:text analysis))
        n (count lines)]
    (loop [i 0 out []]
      (if (>= i n)
        out
        (let [^String line (nth lines i)
              m (re-find struct-header-pattern line)]
          (if-not m
            (recur (inc i) out)
            (let [h-indent (.length ^String (nth m 1))
                  sname ^String (nth m 2)
                  start-line (inc i)
                  [where-idx header-end]
                  (loop [j i]
                    (cond
                      (>= j n) [nil (dec n)]
                      (re-find where-word-pattern ^String (nth lines j)) [j j]
                      (and (> j i)
                           (let [^String ln (nth lines j)
                                 trimmed (str/trim ln)]
                             (and (not (str/blank? trimmed))
                                  (<= (leading-spaces ln) h-indent)))) [nil (dec j)]
                      :else (recur (inc j))))
                  hdr (str/join " " (subvec lines i (min n (inc ^long header-end))))
                  marker (str "structure " sname)
                  idx (.indexOf ^String hdr marker)
                  after-name (if (>= idx 0) (subs hdr (+ idx (.length marker))) "")
                  before-where ^String (first (str/split after-name where-word-pattern 2))
                  before-ext ^String (first (str/split before-where extends-word-pattern 2))
                  header-binders (count-binder-names before-ext)
                  extends-parents (count-extends-parents before-where)]
              (if-not where-idx
                (recur (max (inc i) (inc ^long header-end))
                       (conj out {:name sname :line start-line :fields 0 :field-names [] :soa-parallel 0
                                  :original-witnesses 0 :uncached-eq-pairs 0
                                  :header-binders header-binders :extends-parents extends-parents}))
                (let [[next-i fnames]
                      (loop [j (inc ^long where-idx) field-indent nil open-comment-indent nil fnames []]
                        (if (>= j n)
                          [j fnames]
                          (let [^String ln (nth lines j)
                                ^String raw-ln (nth raw-lines j)
                                trimmed (str/trim ln)]
                            (if (str/blank? trimmed)
                              (let [raw-trimmed (str/trim raw-ln)
                                    next-comment-indent
                                    (cond
                                      (str/starts-with? raw-trimmed "/-")
                                      (if (str/includes? raw-trimmed "-/") nil (leading-spaces raw-ln))
                                      (str/includes? raw-trimmed "-/")
                                      nil
                                      :else open-comment-indent)]
                                (recur (inc j) field-indent next-comment-indent fnames))
                              (let [code-ind (leading-spaces ln)
                                    raw-ind (leading-spaces raw-ln)
                                    ind (if (> code-ind raw-ind)
                                          (if (str/starts-with? (str/trim raw-ln) "/-")
                                            raw-ind
                                            (long (or open-comment-indent raw-ind)))
                                          code-ind)]
                                (if (<= ind h-indent)
                                  [j fnames]
                                  (if (re-find ctor-line-pattern trimmed)
                                    (recur (inc j) field-indent nil fnames)
                                    (let [fi (or field-indent ind)]
                                      (if (= ind fi)
                                        (let [fm (re-find field-start-pattern trimmed)
                                              fname (when fm (nth fm 1))
                                              field? (and fname (not (non-field-keywords fname)))]
                                          (recur (inc j) fi nil (if field? (conj fnames fname) fnames)))
                                        (recur (inc j) fi nil fnames))))))))))]
                  (recur (max (inc i) ^long next-i)
                         (conj out {:name sname :line start-line :fields (count fnames)
                                    :field-names fnames :soa-parallel (soa-parallel-count fnames)
                                    :original-witnesses (original-witness-count fnames)
                                    :uncached-eq-pairs (uncached-eq-pair-count fnames)
                                    :header-binders header-binders :extends-parents extends-parents})))))))))))

(defn inspect-inductive-ctors
  "Return `{:inductive :ctor :name :line :binders}` entries for every constructor of every `inductive`."
  [value]
  (let [lines (s/lines (facts/code value))
        n (count lines)]
    (loop [i 0 out []]
      (if (>= i n)
        out
        (let [^String line (nth lines i)
              m (re-find inductive-header-pattern line)]
          (if-not m
            (recur (inc i) out)
            (let [h-indent (.length ^String (nth m 1))
                  iname ^String (nth m 2)
                  where-idx
                  (loop [j i]
                    (cond
                      (>= j n) nil
                      (re-find where-word-pattern ^String (nth lines j)) j
                      (and (> j i)
                           (let [^String ln (nth lines j)
                                 trimmed (str/trim ln)]
                             (and (not (str/blank? trimmed))
                                  (<= (leading-spaces ln) h-indent)))) nil
                      :else (recur (inc j))))]
              (if-not where-idx
                (recur (inc i) out)
                (let [[next-i ctors]
                      (loop [k (inc ^long where-idx) acc []]
                        (if (>= k n)
                          [k acc]
                          (let [^String ln (nth lines k)
                                trimmed (str/trim ln)]
                            (if (str/blank? trimmed)
                              (recur (inc k) acc)
                              (let [ind (leading-spaces ln)]
                                (if (or (and (<= ind h-indent) (not (.startsWith trimmed "|")))
                                        (.startsWith trimmed "deriving "))
                                  [k acc]
                                  (let [cm (when (<= ind (+ h-indent 4))
                                             (re-find inductive-ctor-pattern ln))]
                                    (if-not cm
                                      (recur (inc k) acc)
                                      (let [cname ^String (nth cm 1)
                                            cline (inc k)
                                            [k2 parts]
                                            (loop [p (inc k) buf [(nth cm 2)]]
                                              (if (>= p n)
                                                [p buf]
                                                (let [^String ln2 (nth lines p)
                                                      tr2 (str/trim ln2)]
                                                  (if (str/blank? tr2)
                                                    (recur (inc p) buf)
                                                    (let [ind2 (leading-spaces ln2)]
                                                      (cond
                                                        (and (<= ind2 h-indent) (not (.startsWith tr2 "|"))) [p buf]
                                                        (.startsWith tr2 "deriving ") [p buf]
                                                        (and (<= ind2 (+ h-indent 4))
                                                             (re-find inductive-ctor-pattern ln2)) [p buf]
                                                        :else (recur (inc p) (conj buf tr2))))))))
                                            binders (count-binder-names (str/join " " parts))]
                                        (recur (long k2) (conj acc {:inductive iname :ctor cname
                                                                    :name (str iname "." cname)
                                                                    :line cline :binders binders})))))))))))]
                  (recur (max (inc i) ^long next-i) (into out ctors)))))))))))

(defn inspect-declarations
  "Return `{:name :kind :line :binders :sigma-count :prod-factors}` entries for `def`/`abbrev`/`theorem`/`lemma`."
  [value]
  (let [lines (s/lines (facts/code value))
        n (count lines)]
    (loop [i 0 out []]
      (if (>= i n)
        out
        (let [^String line (nth lines i)
              m (re-find decl-header-pattern line)]
          (if-not m
            (recur (inc i) out)
            (let [h-indent (.length ^String (nth m 1))
                  kind ^String (nth m 2)
                  dname ^String (nth m 3)
                  start-line (inc i)
                  hdr-end
                  (loop [j i]
                    (cond
                      (>= j (min n (+ i 20))) (dec j)
                      (or (str/includes? ^String (nth lines j) ":=")
                          (re-find where-word-pattern ^String (nth lines j))) j
                      (and (> j i)
                           (let [^String ln (nth lines j)
                                 trimmed (str/trim ln)]
                             (and (not (str/blank? trimmed))
                                  (<= (leading-spaces ln) h-indent)))) (dec j)
                      :else (recur (inc j))))
                  hdr (str/join " " (subvec lines i (min n (inc ^long hdr-end))))
                  marker (str kind " " dname)
                  idx (.indexOf ^String hdr marker)
                  after-name (if (>= idx 0) (subs hdr (+ idx (.length marker))) "")
                  binders (count-binder-names after-name)
                  [sigma-count prod-factors]
                  (if (or (= kind "abbrev") (= kind "def"))
                    (let [block-end
                          (loop [j (inc i)]
                            (cond
                              (>= j (min n (+ i 40))) j
                              (let [^String ln (nth lines j)
                                    trimmed (str/trim ln)]
                                (and (not (str/blank? trimmed))
                                     (<= (leading-spaces ln) h-indent))) j
                              :else (recur (inc j))))
                          block (str/join "\n" (subvec lines i block-end))
                          bidx (.indexOf ^String block marker)
                          bafter (if (>= bidx 0) (subs block (+ bidx (.length marker))) "")
                          [sig rhs-part] (str/split bafter #":=" 2)]
                      (if-not rhs-part
                        [0 0]
                        (let [[_ ret-type] (split-at-top-level-colon ^String sig)
                              type-alias? (or (= kind "abbrev")
                                              (and ret-type
                                                   (boolean (re-find type-return-pattern
                                                                     (str/trim ^String ret-type)))))
                              rhs (str/trim ^String rhs-part)]
                          (if (and type-alias?
                                   (not (str/starts-with? rhs "by "))
                                   (not (str/starts-with? rhs "by\n"))
                                   (not (str/starts-with? rhs "fun "))
                                   (not (str/starts-with? rhs "match ")))
                            [(count (re-seq sigma-ctor-pattern rhs))
                             (let [prods (count-top-level-char rhs (int \u00d7))]
                               (if (pos? prods) (inc prods) 0))]
                            [0 0]))))
                    [0 0])]
              (recur (inc i)
                     (conj out {:name dname :kind kind :line start-line
                                :binders binders :sigma-count sigma-count :prod-factors prod-factors})))))))))

(defn count-variable-lines
  "Count `variable` declaration lines in a masked Lean source."
  [value]
  (let [lines (s/lines (facts/code value))]
    (loop [i 0 total 0 first-line nil]
      (if (>= i (count lines))
        {:count total :line (or first-line 1)}
        (let [^String line (nth lines i)]
          (if (re-find variable-line-pattern line)
            (recur (inc i) (inc total) (or first-line (inc i)))
            (recur (inc i) total first-line)))))))

(def default-options
  "Default size/shape limits and per-entry ratchets."
  {:struct-limit max-structure-fields
   :header-limit max-structure-header-binders
   :extends-parents-limit max-extends-parents
   :extends-fields-limit max-extends-own-fields
   :soa-limit max-soa-parallel-fields
   :original-witness-limit max-original-witness-fields
   :uncached-eq-limit max-uncached-eq-pairs
   :decl-limit max-decl-binders
   :inductive-ctor-limit max-inductive-ctor-binders
   :sigma-limit max-type-alias-sigmas
   :prod-limit max-type-alias-prod-factors
   :var-limit max-variable-lines
   :struct-ratchets grandfathered-structures
   :header-ratchets grandfathered-structure-headers
   :extends-fields-ratchets grandfathered-extends-fields
   :soa-ratchets grandfathered-soa-structures
   :original-witness-ratchets grandfathered-original-witness-structures
   :uncached-eq-ratchets grandfathered-uncached-eq-structures
   :decl-ratchets grandfathered-decl-binders
   :inductive-ctor-ratchets grandfathered-inductive-ctors
   :sigma-ratchets grandfathered-sigma-aliases
   :prod-ratchets grandfathered-prod-aliases
   :var-ratchets grandfathered-variable-files})

(defn analyze-file
  "Parse all size/shape facts of one Lean source once."
  [value]
  {:structs (inspect-structures value)
   :inductive-ctors (inspect-inductive-ctors value)
   :decls (inspect-declarations value)
   :vars (count-variable-lines value)})

(defn violations-from-analysis
  "Compute `{:line :message}` findings from a pre-parsed `analyze-file` result."
  ([path parsed] (violations-from-analysis path parsed default-options))
  ([path {:keys [structs inductive-ctors decls vars]} opts]
   (let [{:keys [struct-limit header-limit extends-parents-limit extends-fields-limit soa-limit
                 original-witness-limit uncached-eq-limit
                 decl-limit inductive-ctor-limit sigma-limit prod-limit var-limit
                 struct-ratchets header-ratchets extends-fields-ratchets soa-ratchets
                 original-witness-ratchets uncached-eq-ratchets
                 decl-ratchets inductive-ctor-ratchets sigma-ratchets prod-ratchets var-ratchets]}
         (merge default-options opts)
         struct-findings
         (mapcat
           (fn [{:keys [name line fields soa-parallel original-witnesses uncached-eq-pairs
                        header-binders extends-parents]}]
             (let [flimit (get struct-ratchets [path name] struct-limit)
                   hlimit (get header-ratchets [path name] header-limit)
                   eflimit (get extends-fields-ratchets [path name] extends-fields-limit)
                   slimit (get soa-ratchets [path name] soa-limit)
                   olimit (get original-witness-ratchets [path name] original-witness-limit)
                   elimit (get uncached-eq-ratchets [path name] uncached-eq-limit)]
               (cond-> []
                 (> ^long fields ^long flimit)
                 (conj {:line line
                        :message (str "structure " name " has " fields " fields (limit " flimit
                                      "); decompose into compact named sub-records")})
                 (> ^long header-binders ^long hlimit)
                 (conj {:line line
                        :message (str "structure " name " has " header-binders " header binders (limit " hlimit
                                      "); bundle repeated parameters into a compact context structure")})
                 (> ^long extends-parents ^long extends-parents-limit)
                 (conj {:line line
                        :message (str "structure " name " extends " extends-parents " parents (limit "
                                      extends-parents-limit "); prefer explicit composition fields over multi-parent extends")})
                 (and (pos? ^long extends-parents) (> ^long fields ^long eflimit))
                 (conj {:line line
                        :message (str "structure " name " uses `extends` with " fields " own fields (limit "
                                      eflimit "); prefer composition fields over wide `extends`")})
                 (> ^long soa-parallel ^long slimit)
                 (conj {:line line
                        :message (str "structure " name " has " soa-parallel " parallel SoA fields (limit "
                                      slimit "); group into named AoS sub-records or Fin-indexed families")})
                 (> ^long original-witnesses ^long olimit)
                 (conj {:line line
                        :message (str "structure " name " has " original-witnesses " `*_original` witness fields (limit "
                                      olimit "); reference the parent owner directly instead of copying fields")})
                 (> ^long uncached-eq-pairs ^long elimit)
                 (conj {:line line
                        :message (str "structure " name " has " uncached-eq-pairs " uncached `(x, x_eq)` pairs (limit "
                                      elimit "); pair cached values with `Purelib.Data.Cached` or a separate `Prop` laws bundle")}))))
           structs)
         ind-findings
         (keep
           (fn [{:keys [name line binders]}]
             (let [climit (get inductive-ctor-ratchets [path name] inductive-ctor-limit)]
               (when (> ^long binders ^long climit)
                 {:line line
                  :message (str "inductive constructor " name " has " binders " binders (limit " climit
                                "); bundle arguments into a compact payload structure")})))
           inductive-ctors)
         decl-findings
         (mapcat
           (fn [{:keys [name kind line binders sigma-count prod-factors]}]
             (let [dlimit (get decl-ratchets [path name] decl-limit)
                   slimit (get sigma-ratchets [path name] sigma-limit)
                   plimit (get prod-ratchets [path name] prod-limit)]
               (cond-> []
                 (> ^long binders ^long dlimit)
                 (conj {:line line
                        :message (str kind " " name " has " binders " binders (limit " dlimit
                                      "); bundle repeated parameters into a compact context structure")})
                 (> ^long sigma-count ^long slimit)
                 (conj {:line line
                        :message (str "type alias " name " nests " sigma-count " `Sigma`/`PSigma` levels (limit "
                                      slimit "); replace with a nominal `structure`")})
                 (> ^long prod-factors ^long plimit)
                 (conj {:line line
                        :message (str "type alias " name " has " prod-factors " `Prod` (`×`) factors (limit "
                                      plimit "); replace with a nominal `structure`")}))))
           decls)
         {:keys [count line]} vars
         vlimit (get var-ratchets path var-limit)
         var-finding
         (when (> ^long count ^long vlimit)
           [{:line line
             :message (str "module has " count " `variable` lines (limit " vlimit
                           "); bundle repeated telescopes into compact context structures")}])]
     (vec (concat struct-findings ind-findings decl-findings var-finding)))))

(defn violations
  "Return `{:line :message}` findings for any `structure`, `inductive` ctor, declaration, type alias, or module exceeding its ratcheted limit."
  ([path value] (violations path value default-options))
  ([path value opts] (violations-from-analysis path (analyze-file value) opts)))

(defn- record-max [m k ^long v]
  (let [prev (get m k)]
    (if (or (nil? prev) (> v ^long prev)) (assoc m k v) m)))

(def empty-observations
  "Empty accumulator for tracking observed counts of ratcheted entries across an inventory scan."
  {:struct-ratchets {}
   :header-ratchets {}
   :extends-fields-ratchets {}
   :soa-ratchets {}
   :original-witness-ratchets {}
   :uncached-eq-ratchets {}
   :decl-ratchets {}
   :inductive-ctor-ratchets {}
   :sigma-ratchets {}
   :prod-ratchets {}
   :var-ratchets {}})

(defn observe-analysis
  "Update ratcheted-entry observations from one pre-parsed module so stale ratchets can be detected."
  ([obs path parsed] (observe-analysis obs path parsed default-options))
  ([obs path {:keys [structs inductive-ctors decls vars]} opts]
   (let [{:keys [struct-ratchets header-ratchets extends-fields-ratchets soa-ratchets
                 original-witness-ratchets uncached-eq-ratchets
                 decl-ratchets inductive-ctor-ratchets sigma-ratchets prod-ratchets var-ratchets]}
         (merge default-options opts)
         obs (reduce
               (fn [acc {:keys [name fields soa-parallel original-witnesses uncached-eq-pairs
                                header-binders extends-parents]}]
                 (let [k [path name]]
                   (cond-> acc
                     (contains? struct-ratchets k) (update :struct-ratchets record-max k fields)
                     (contains? header-ratchets k) (update :header-ratchets record-max k header-binders)
                     (and (pos? ^long extends-parents) (contains? extends-fields-ratchets k))
                     (update :extends-fields-ratchets record-max k fields)
                     (contains? soa-ratchets k) (update :soa-ratchets record-max k soa-parallel)
                     (contains? original-witness-ratchets k)
                     (update :original-witness-ratchets record-max k original-witnesses)
                     (contains? uncached-eq-ratchets k)
                     (update :uncached-eq-ratchets record-max k uncached-eq-pairs))))
               obs structs)
         obs (reduce
               (fn [acc {:keys [name binders]}]
                 (let [k [path name]]
                   (cond-> acc
                     (contains? inductive-ctor-ratchets k) (update :inductive-ctor-ratchets record-max k binders))))
               obs inductive-ctors)
         obs (reduce
               (fn [acc {:keys [name binders sigma-count prod-factors]}]
                 (let [k [path name]]
                   (cond-> acc
                     (contains? decl-ratchets k) (update :decl-ratchets record-max k binders)
                     (contains? sigma-ratchets k) (update :sigma-ratchets record-max k sigma-count)
                     (contains? prod-ratchets k) (update :prod-ratchets record-max k prod-factors))))
               obs decls)]
     (cond-> obs
       (contains? var-ratchets path) (update :var-ratchets record-max path (:count vars))))))

(def ^:private ratchet-specs
  [[:struct-ratchets :struct-limit "structure field-count"]
   [:header-ratchets :header-limit "structure header-binder"]
   [:extends-fields-ratchets :extends-fields-limit "extends own-field"]
   [:soa-ratchets :soa-limit "SoA parallel-field"]
   [:original-witness-ratchets :original-witness-limit "`*_original` witness"]
   [:uncached-eq-ratchets :uncached-eq-limit "uncached `(x, x_eq)` pair"]
   [:decl-ratchets :decl-limit "declaration binder"]
   [:inductive-ctor-ratchets :inductive-ctor-limit "inductive constructor binder"]
   [:sigma-ratchets :sigma-limit "nested Sigma alias"]
   [:prod-ratchets :prod-limit "wide Prod alias"]
   [:var-ratchets :var-limit "variable-line"]])

(defn stale-ratchets
  "Return human-readable diagnostics for any ratchet entry that is missing, at/below the default limit, or looser than actual."
  ([observed] (stale-ratchets observed default-options))
  ([observed opts]
   (let [cfg (merge default-options opts)]
     (vec
       (for [[rkey lkey label] ratchet-specs
             :let [ratchets (get cfg rkey)
                   limit (long (get cfg lkey))
                   obs-map (get observed rkey)]
             [k recorded] (sort-by (comp pr-str key) ratchets)
             :let [rec (long recorded)
                   actual (get obs-map k)]
             :when (or (nil? actual) (<= ^long actual limit) (< ^long actual rec))]
         (cond
           (nil? actual)
           (str "stale " label " ratchet for " (pr-str k)
                " (recorded " rec ", not found in active sources); remove entry")
           (<= ^long actual limit)
           (str "stale " label " ratchet for " (pr-str k)
                " (recorded " rec ", actual " actual " <= default limit " limit "); remove entry")
           :else
           (str "stale " label " ratchet for " (pr-str k)
                " (recorded " rec ", actual " actual "); tighten ratchet to " actual)))))))

(defn check-all!
  "Require zero structure/inductive/declaration/variable size limit violations across all scanned findings."
  [findings]
  (require! (empty? findings)
            (str "structure/variable size limits exceeded: "
                 (str/join "; " (take 10 findings))
                 (when (> (count findings) 10)
                   (str " ... (" (count findings) " total)")))))

(defn check-ratchets!
  "Require zero stale ratchets across all ratcheted limit tables."
  ([observed] (check-ratchets! observed default-options))
  ([observed opts]
   (let [stale (stale-ratchets observed opts)]
     (require! (empty? stale)
               (str "stale structure/variable ratchets found (tighten or remove): "
                    (str/join "; " (take 10 stale))
                    (when (> (count stale) 10)
                      (str " ... (" (count stale) " total)")))))))
