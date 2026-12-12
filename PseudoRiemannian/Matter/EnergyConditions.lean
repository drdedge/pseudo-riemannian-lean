import PseudoRiemannian.Matter.EnergyConditions.Basic
import PseudoRiemannian.Matter.EnergyConditions.Focusing
import PseudoRiemannian.Matter.EnergyConditions.NullFocusing
import PseudoRiemannian.Matter.EnergyConditions.Caustic
import PseudoRiemannian.Matter.EnergyConditions.CausalStructure
import PseudoRiemannian.Matter.EnergyConditions.Singularity
import PseudoRiemannian.Matter.EnergyConditions.SingularityWitnesses
import PseudoRiemannian.Matter.EnergyConditions.FocusingInstances

/-!
# Classical Energy Conditions and Raychaudhuri Focusing

This module re-exports the four classical pointwise energy conditions, their characterizations for
standard matter models, and the Raychaudhuri focusing theorem:

1. `PseudoRiemannian.Matter.EnergyConditions.Basic`:
   * Causal predicates and contractions (`inner`, `IsNull`, `IsTimelike`, `IsCausal`,
     `contract02`, `fluxVec`).
   * Pointwise energy conditions (`SatisfiesNEC`, `SatisfiesWEC`, `SatisfiesSEC`, `SatisfiesDEC`)
     and Lorentzian reverse Cauchy–Schwarz (`ReverseCauchySchwarz`).
   * Perfect fluid and minimally coupled scalar field characterizations.
2. `PseudoRiemannian.Matter.EnergyConditions.Focusing`:
   * Timelike convergence from SEC (`ricci_contract_nonneg_of_sec`, `ricci_u_u_nonneg_of_sec`).
   * Nonnegativity of shear squared on a Lorentzian orthonormal coframe
     (`congruenceShearSq_nonneg`).
   * Raychaudhuri focusing theorems (`raychaudhuri_focusing_of_sec`,
     `raychaudhuri_focusing_of_sec_orthonormal`).
-/
