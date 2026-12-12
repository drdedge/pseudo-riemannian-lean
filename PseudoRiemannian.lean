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
import PseudoRiemannian.Solutions.PPWave
import PseudoRiemannian.Solutions.TimeFunctions
import PseudoRiemannian.Solutions.GaussBonnetSolutions
import PseudoRiemannian.Solutions.Geodesics

-- Local comparison with Mathlib's positive-definite Levi-Civita connection
import PseudoRiemannian.MathlibBridgeLocal

-- Whole-history ODE & asymptotic analysis
import PseudoRiemannian.Analysis.BangToCrunch
import PseudoRiemannian.Analysis.EndpointLimits

-- Reviewer's index of headline results (restated statements). Kept in the umbrella: it only adds
-- `main_*` restatements in the `PseudoRiemannian` namespace and imports nothing outside the
-- library, so downstream users can cite these names and the API docs cover them.
-- The tutorial example `PseudoRiemannian.Examples.AddYourOwnMetric` (namespace `IngoingEF`) is
-- deliberately not imported here; CI builds and audits it via `PseudoRiemannian.Test.Audit`.
import PseudoRiemannian.MainResults

import PseudoRiemannian.Hypersurface.ADMEvolutionEinstein
import PseudoRiemannian.Matter.EnergyConditions.TrappedSurfaceIndex
import PseudoRiemannian.Solutions.KerrSchildBackground
import PseudoRiemannian.Solutions.KerrSchildFrame
import PseudoRiemannian.Solutions.KerrSchildVacuum

import PseudoRiemannian.Matter.EnergyConditions.PenroseSpacetime
import PseudoRiemannian.Matter.EnergyConditions.PenroseMilnePenrose
import PseudoRiemannian.Matter.EnergyConditions.PenroseNextBundleChecks
import PseudoRiemannian.Matter.EnergyConditions.PenroseNextCausalChecks
import PseudoRiemannian.Matter.EnergyConditions.PenroseNextCompleteLipschitz
import PseudoRiemannian.Matter.EnergyConditions.PenroseNextFieldChecks
import PseudoRiemannian.Matter.EnergyConditions.PenroseNextLabelSpace
import PseudoRiemannian.Matter.EnergyConditions.PenroseNextMilne
import PseudoRiemannian.Matter.EnergyConditions.PenroseNextTheorem
import PseudoRiemannian.Matter.EnergyConditions.PenroseNextTransportArc
import PseudoRiemannian.Matter.EnergyConditions.PenroseNextTransportTest
import PseudoRiemannian.Matter.EnergyConditions.PenroseNextTubeAssembly
import PseudoRiemannian.Matter.EnergyConditions.PenroseNextTubeExample
import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicCurveSection
import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicFermiExtension
import PseudoRiemannian.Matter.EnergyConditions.PenroseIntrinsicTubeCover
import PseudoRiemannian.Matter.EnergyConditions.PenroseLocalTheorem
import PseudoRiemannian.Matter.EnergyConditions.ClassicalCauchy
import PseudoRiemannian.Matter.EnergyConditions.ClassicalCausal
import PseudoRiemannian.Matter.EnergyConditions.ClassicalConfinement
import PseudoRiemannian.Matter.EnergyConditions.ClassicalCrossing
import PseudoRiemannian.Matter.EnergyConditions.ClassicalDiamonds
import PseudoRiemannian.Matter.EnergyConditions.ClassicalEmbedding
import PseudoRiemannian.Matter.EnergyConditions.ClassicalEscape
import PseudoRiemannian.Matter.EnergyConditions.ClassicalExit
import PseudoRiemannian.Matter.EnergyConditions.ClassicalExpansion
import PseudoRiemannian.Matter.EnergyConditions.ClassicalGaussLemma
import PseudoRiemannian.Matter.EnergyConditions.ClassicalMeanCurvature
import PseudoRiemannian.Matter.EnergyConditions.ClassicalNormalNeighbourhood
import PseudoRiemannian.Matter.EnergyConditions.ClassicalNormalVariation
import PseudoRiemannian.Matter.EnergyConditions.ClassicalRegularity
import PseudoRiemannian.Matter.EnergyConditions.ClassicalRicci
import PseudoRiemannian.Matter.EnergyConditions.ClassicalSpacetime
import PseudoRiemannian.Matter.EnergyConditions.ClassicalSurface
import PseudoRiemannian.Matter.EnergyConditions.PenroseClassicalAtlas
import PseudoRiemannian.Matter.EnergyConditions.PenroseClassicalCausality
import PseudoRiemannian.Matter.EnergyConditions.PenroseClassicalComparison
import PseudoRiemannian.Matter.EnergyConditions.PenroseClassicalGlobal
import PseudoRiemannian.Matter.EnergyConditions.PenroseClassicalLimit
import PseudoRiemannian.Matter.EnergyConditions.PenroseClassicalOrbit
import PseudoRiemannian.Matter.EnergyConditions.PenroseClassicalSequence
import PseudoRiemannian.Matter.EnergyConditions.PenroseClassicalTheorem

/-!
# PseudoRiemannian

A sorry-free Lean 4 library for pseudo-Riemannian (in particular Lorentzian) geometry in a
coordinate chart, aimed at general relativity.
-/
