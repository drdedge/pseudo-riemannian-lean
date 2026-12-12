-- Basic: differential calculus, metric fields, curvature, Bianchi, diffeomorphisms, geodesics
import PseudoRiemannian.Basic.PartialDeriv
import PseudoRiemannian.Basic.MetricField
import PseudoRiemannian.Basic.Christoffel
import PseudoRiemannian.Basic.CovariantDeriv
import PseudoRiemannian.Basic.Riemann
import PseudoRiemannian.Basic.CurvatureDefs
import PseudoRiemannian.Basic.Bianchi
import PseudoRiemannian.Basic.RicciEinstein
import PseudoRiemannian.Basic.WeylKretschmann
import PseudoRiemannian.Basic.Sanity
import PseudoRiemannian.Basic.Diffeomorphism
import PseudoRiemannian.Basic.Atlas
import PseudoRiemannian.Basic.Geodesic

-- Diagonal metric reductions
import PseudoRiemannian.Diagonal.Basic
import PseudoRiemannian.Diagonal.Curvature

-- Orthonormal frames & Cartan structure equations
import PseudoRiemannian.Frame.Coframe
import PseudoRiemannian.Frame.Cartan
import PseudoRiemannian.Frame.Equivalence
import PseudoRiemannian.Frame.BianchiClassA

-- Hypersurfaces, 3+1 decomposition & congruences
import PseudoRiemannian.Hypersurface.GaussianNormal
import PseudoRiemannian.Hypersurface.GaussCodazzi
import PseudoRiemannian.Hypersurface.Constraints
import PseudoRiemannian.Hypersurface.Raychaudhuri
import PseudoRiemannian.Hypersurface.Lapse
import PseudoRiemannian.Hypersurface.ADM
import PseudoRiemannian.Hypersurface.ADMCurvature
import PseudoRiemannian.Hypersurface.LapseCurvature
import PseudoRiemannian.Hypersurface.LapseCosmology
import PseudoRiemannian.Hypersurface.CongruenceKinematics
import PseudoRiemannian.Hypersurface.GeneralRaychaudhuri
import PseudoRiemannian.Hypersurface.LevelSet
import PseudoRiemannian.Hypersurface.ChartTransport

-- Integral identities, first variations & 4D Chern-Gauss-Bonnet
import PseudoRiemannian.Integral.VolumeDivergence
import PseudoRiemannian.Integral.AtlasIntegral
import PseudoRiemannian.Integral.EinsteinHilbert
import PseudoRiemannian.Integral.ParamCalculus
import PseudoRiemannian.Integral.PalatiniVariation
import PseudoRiemannian.Integral.FirstVariation
import PseudoRiemannian.Integral.ADMVariation
import PseudoRiemannian.Integral.Minisuperspace
import PseudoRiemannian.Integral.ChernGaussBonnet
import PseudoRiemannian.Integral.ChernGaussBonnet.MyersCosmology

-- Standard matter, energy conditions & scalar-tensor building blocks
import PseudoRiemannian.Matter.StressEnergy
import PseudoRiemannian.Matter.CosmologyMatter
import PseudoRiemannian.Matter.KantowskiSachsMatter
import PseudoRiemannian.Matter.DoubleDualRiemann
import PseudoRiemannian.Matter.ScalarTensorFLRW
import PseudoRiemannian.Matter.EnergyConditions

-- Exact solutions & 1D time-function / geodesic / Gauss-Bonnet bridges
import PseudoRiemannian.Solutions.Minkowski
import PseudoRiemannian.Solutions.DeSitter
import PseudoRiemannian.Solutions.FLRW
import PseudoRiemannian.Solutions.BianchiKasner
import PseudoRiemannian.Solutions.BianchiIX
import PseudoRiemannian.Solutions.StaticSpherical
import PseudoRiemannian.Solutions.Schwarzschild
import PseudoRiemannian.Solutions.SchwarzschildDeSitter
import PseudoRiemannian.Solutions.ReissnerNordstrom
import PseudoRiemannian.Solutions.KantowskiSachs
import PseudoRiemannian.Solutions.KerrTetrad
import PseudoRiemannian.Solutions.Kerr
import PseudoRiemannian.Solutions.KerrSpecification
import PseudoRiemannian.Solutions.KerrDual
import PseudoRiemannian.Solutions.KerrMixedInvariant
import PseudoRiemannian.Solutions.KerrGradientInvariants
import PseudoRiemannian.Solutions.PPWave
import PseudoRiemannian.Solutions.TimeFunctions
import PseudoRiemannian.Solutions.GaussBonnetSolutions
import PseudoRiemannian.Solutions.Geodesics

-- Local comparison with Mathlib's positive-definite Levi-Civita connection
import PseudoRiemannian.MathlibBridgeLocal

-- Whole-history ODE & asymptotic analysis
import PseudoRiemannian.Analysis.BangToCrunch
import PseudoRiemannian.Analysis.EndpointLimits
-- Programmes H, I, J (session prog-hij)
import PseudoRiemannian.Thermo.KerrHorizon
import PseudoRiemannian.Thermo.KerrHorizonCurvature
import PseudoRiemannian.Waves.InvariantBlindness
import PseudoRiemannian.Waves.PlaneWaveGeodesics
import PseudoRiemannian.DoubleCopy.KerrSchildSingleCopy
import PseudoRiemannian.DoubleCopy.KerrSchildFlat

-- Reviewer's index of headline results (restated statements). Kept in the umbrella: it only adds
-- `main_*` restatements in the `PseudoRiemannian` namespace and imports nothing outside the
-- library, so downstream users can cite these names and the API docs cover them.
-- The tutorial example `PseudoRiemannian.Examples.AddYourOwnMetric` (namespace `IngoingEF`) is
-- deliberately not imported here; CI builds and audits it via `PseudoRiemannian.Test.Audit`.
import PseudoRiemannian.MainResults
-- Programme F (research): Fab Four / Horndeski on FLRW
import PseudoRiemannian.Matter.Horndeski.FabFourFLRW
-- Programme F (research): Laguerre inequality for real-rooted quartics
import PseudoRiemannian.Matter.Horndeski.LaguerreQuartic
import PseudoRiemannian.Matter.Horndeski.StealthAngular

-- Programme B: hidden symmetries (Killing tensors, Killing-Yano / principal tensor, Carter constant)
import PseudoRiemannian.Symmetry.KillingTensor
import PseudoRiemannian.Symmetry.LowerCovDeriv
import PseudoRiemannian.Symmetry.KillingYano
import PseudoRiemannian.Symmetry.KillingYanoTheorems
import PseudoRiemannian.Solutions.CarterMetric
import PseudoRiemannian.Solutions.CarterMetricHiddenSymmetry
import PseudoRiemannian.Solutions.CarterMetricKerrAlgebra
import PseudoRiemannian.Solutions.CarterMetricKerr
import PseudoRiemannian.Solutions.CarterMetricKerrSeparation
import PseudoRiemannian.Solutions.CarterMetricKerrRadial
import PseudoRiemannian.Symmetry.Pullback
import PseudoRiemannian.Solutions.CarterMetricKerrPullback
import PseudoRiemannian.Solutions.CarterMetricKerrTower
import PseudoRiemannian.Solutions.CarterMetricKerrWitness
import PseudoRiemannian.Symmetry.LorentzForce
import PseudoRiemannian.Solutions.CarterMetricKerrNewmanPullback
import PseudoRiemannian.Solutions.CarterMetricKerrNewmanTower
import PseudoRiemannian.Solutions.CarterMetricKerrNewmanCharged
-- Programme D: curvature-blow-up endpoint inextendibility and explicit Kerr null geodesics
import PseudoRiemannian.Analysis.Inextendibility
import PseudoRiemannian.Solutions.KerrGeodesics
import PseudoRiemannian.Analysis.InextendibilityCurvatureOperator
import PseudoRiemannian.Solutions.KerrGeodesicsRing
import PseudoRiemannian.Solutions.KerrGeodesicsEndpoint
-- Programme E: Maxwell fields and Einstein–Maxwell solutions
import PseudoRiemannian.Maxwell.Basic
import PseudoRiemannian.Maxwell.Conservation
import PseudoRiemannian.Solutions.ReissnerNordstromMaxwell
import PseudoRiemannian.Maxwell.Frame
import PseudoRiemannian.Solutions.KerrNewmanMetric
import PseudoRiemannian.Solutions.KerrNewmanTetrad
import PseudoRiemannian.Solutions.KerrNewman
import PseudoRiemannian.Solutions.KerrNewmanLimits
import PseudoRiemannian.Solutions.KerrNewmanMaxwell
import PseudoRiemannian.Solutions.KerrNewmanInvariants
import PseudoRiemannian.Solutions.KerrNewmanThreshold
import PseudoRiemannian.Solutions.KerrNewmanThresholdConverse
import PseudoRiemannian.Solutions.KerrNewmanThresholdMonotone
import PseudoRiemannian.Solutions.KerrNewmanCriticalSpinRegularity
import PseudoRiemannian.Solutions.KerrNewmanMaxwellThreshold

-- Programme G: Newman–Penrose scalars and Petrov types (research/gr-g-newman-penrose)
import PseudoRiemannian.NP.Basic
import PseudoRiemannian.NP.Metric
import PseudoRiemannian.NP.Kerr
import PseudoRiemannian.NP.PPWave
import PseudoRiemannian.NP.FLRW
import PseudoRiemannian.NP.KerrLinks
import PseudoRiemannian.NP.Invariance
import PseudoRiemannian.NP.WeylBridge
import PseudoRiemannian.NP.InvariantJ
import PseudoRiemannian.Thermo.KerrWaldEntropy
import PseudoRiemannian.DoubleCopy.KerrWeylDoubleCopy
import PseudoRiemannian.Thermo.KerrWaldCrossSection
import PseudoRiemannian.Waves.KretschmannBridge

/-!
# PseudoRiemannian

A sorry-free Lean 4 library for pseudo-Riemannian (in particular Lorentzian) geometry in a
coordinate chart, aimed at general relativity.
-/
