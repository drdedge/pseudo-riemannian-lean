import PseudoRiemannian.Matter.EnergyConditions.PenroseVariation
import PseudoRiemannian.Matter.EnergyConditions.PenroseDeform

/-!
# Linear screen profiles in actual families of variations

The screen displacement is (T − r)e with covariant derivative −e. Thus
the unintegrated second derivative of half the squared speed is one
minus a sectional tidal term plus the derivative of the longitudinal
acceleration. The two parameters can be restricted to a local open
neighborhood of each (r,0). We do not require a global variation chart.
-/

namespace PseudoRiemannian.Penrose

open Set Filter
open scoped Topology ContDiff

namespace Variation

variable (G : Variation 2 4) {r u T : ℝ}

private def swapParams (p : ℝ × ℝ) : Fin 2 → ℝ := ![p.2,p.1]

private theorem swapParams_cont : Continuous swapParams := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_snd
  · exact continuous_fst

private theorem energy_regular (hg : G.ambient.IsSmooth 2) (hG : G.Regular 3) :
    ContDiffOn ℝ 2 (G.energy 0) G.domain := by
  unfold energy pair MetricField.inner
  refine contDiffOn_const.mul (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_)
  exact (((hg μ ν).comp (G.contDiffOn_point (hG.of_le (by norm_num))) G.maps).mul
    (G.vel_reg hG 0 μ)).mul (G.vel_reg hG 0 ν)

private theorem twice (hp : ![r,u] ∈ G.domain)
    (hg : G.ambient.IsSmooth 2) (hG : G.Regular 3) :
    deriv (deriv (fun v => G.energy 0 ![r,v])) u =
      partialDeriv 1 (partialDeriv 1 (G.energy 0)) ![r,u] := by
  have hd := differentiableAt_partialDeriv 1 G.isOpen_domain hp le_rfl (G.energy_regular hg hG)
  have h := hd.hasFDerivAt.comp_hasDerivAt u (row r u)
  apply HasDerivAt.deriv
  apply h.congr_of_eventuallyEq
  filter_upwards [(row r u).continuousAt (G.isOpen_domain.mem_nhds hp)] with v hv
  exact (G.energy_slice hv hg hG).deriv.trans
    (G.first_variation hv (fun μ ν => (hg μ ν).of_le (by norm_num))
      (hG.of_le (by norm_num)) 0 1).symm

private theorem second_cont (hp : ![r,0] ∈ G.domain)
    (hg : G.ambient.IsSmooth 2) (hG : G.Regular 3) :
    ContinuousAt (fun p : ℝ × ℝ => deriv (deriv (fun v => G.energy 0 ![p.2,v])) p.1)
      (0,r) := by
  have h1 : ContDiffOn ℝ 1 (partialDeriv 1 (G.energy 0)) G.domain :=
    contDiffOn_partialDeriv 1 G.isOpen_domain (G.energy_regular hg hG)
  have h2 : ContDiffOn ℝ 0 (partialDeriv 1 (partialDeriv 1 (G.energy 0))) G.domain :=
    contDiffOn_partialDeriv 1 G.isOpen_domain h1
  have hc := (h2.continuousOn.continuousAt (G.isOpen_domain.mem_nhds hp)).comp
    (f := swapParams) (x := ((0 : ℝ),r)) swapParams_cont.continuousAt
  apply hc.congr_of_eventuallyEq
  filter_upwards [swapParams_cont.continuousAt (x := ((0 : ℝ),r))
    (G.isOpen_domain.mem_nhds hp)] with p h
  exact G.twice h hg hG

/-- Geometric data of a screen variation near a point on the original
ray. The longitudinal scalar B measures g(DₛV,T), rather than an
assumption on derivatives of the energy. -/
structure LinearProfile (r T R : ℝ) (B : ℝ → ℝ) (e : Fin 4 → ℝ) : Prop where
  mem : ![r,0] ∈ G.domain
  smooth : G.ambient.IsSmooth 2
  regular : G.Regular 3
  affine : G.D 0 (G.vel 0) ![r,0] = 0
  null : G.ambient.IsNull (G.point ![r,0]) (G.vel 0 ![r,0])
  unit : G.ambient.inner (G.point ![r,0]) e e = 1
  orthogonal : G.ambient.inner (G.point ![r,0]) e (G.vel 0 ![r,0]) = 0
  tidal : G.ambient.screenTidal (G.point ![r,0]) (G.vel 0 ![r,0]) e e = R
  displacement : G.vel 1 ![r,0] = (T - r) • e
  transport : G.D 0 (G.vel 1) ![r,0] = (-1 : ℝ) • e
  primitive : G.longitudinal =ᶠ[𝓝 r] B

variable {G} {R : ℝ} {B : ℝ → ℝ} {e : Fin 4 → ℝ}

theorem LinearProfile.first (h : G.LinearProfile r T R B e) :
    HasDerivAt (fun v => G.energy 0 ![r,v]) 0 0 := by
  have d := G.energy_slice h.mem h.smooth h.regular
  unfold pair at d
  rw [h.transport] at d
  have hs := G.ambient.inner_smul_left (G.point ![r,0]) (-1) e (G.vel 0 ![r,0])
  rw [h.orthogonal, mul_zero] at hs
  rw [show G.ambient.inner (G.point ![r,0]) ((-1 : ℝ) • e) (G.vel 0 ![r,0]) = 0 from hs] at d
  exact d

theorem LinearProfile.second (h : G.LinearProfile r T R B e) :
    HasDerivAt (deriv (fun v => G.energy 0 ![r,v]))
      (1 - (T-r)^2 * R + deriv B r) 0 := by
  have d := G.energy_second h.mem h.smooth h.regular h.affine
  have hs : G.ambient.inner (G.point ![r,0]) ((-1 : ℝ) • e) ((-1 : ℝ) • e) = 1 := by
    change G.ambient.inner _ (fun i => -1 * e i) (fun i => -1 * e i) = _
    rw [MetricField.inner_smul_left, MetricField.inner_smul_right, h.unit]
    norm_num
  unfold pair at d
  rw [h.displacement, h.transport, hs, MetricField.screenTidal_smul,
    h.tidal, ← sq, h.primitive.deriv_eq] at d
  exact d

/-- Restrict an equality near (ε,r) to a fixed r. -/
private theorem slice_eq {E : ℝ → ℝ → ℝ}
    (he : (fun p : ℝ × ℝ => E p.1 p.2) =ᶠ[𝓝 (u,r)]
      (fun p => G.energy 0 ![p.2,p.1])) :
    (fun v => E v r) =ᶠ[𝓝 u] (fun v => G.energy 0 ![r,v]) := by
  exact he.comp_tendsto (show Tendsto (fun v => (v,r)) (𝓝 u) (𝓝 (u,r)) from
    (continuous_id.prodMk continuous_const).continuousAt)

end Variation

/-- A patch can be chosen separately at each r for the *same* energy
function. The proof includes joint continuity of the second derivatives. -/
theorem energyJet_of_linear_profiles {T : ℝ} {R B : ℝ → ℝ} {E : ℝ → ℝ → ℝ}
    (patches : ∀ r ∈ Icc 0 T, ∃ (G : Variation 2 4) (e : Fin 4 → ℝ),
      G.LinearProfile r T (R r) B e ∧
        (fun p : ℝ × ℝ => E p.1 p.2) =ᶠ[𝓝 ((0 : ℝ),r)]
          (fun p => G.energy 0 ![p.2,p.1])) :
    EnergyJet T (fun t => 1 - (T-t)^2 * R t + deriv B t) E := by
  constructor
  · intro r hr
    obtain ⟨G,e,h,he⟩ := patches r hr
    exact (Variation.slice_eq he).eq_of_nhds.trans (by
      unfold Variation.energy Variation.pair
      rw [show G.ambient.inner (G.point ![r,0]) (G.vel 0 ![r,0]) (G.vel 0 ![r,0]) = 0 from h.null,
        mul_zero])
  · intro r hr
    obtain ⟨G,e,h,he⟩ := patches r hr
    exact h.first.congr_of_eventuallyEq (Variation.slice_eq he)
  · intro r hr
    obtain ⟨G,e,h,he⟩ := patches r hr
    exact h.second.congr_of_eventuallyEq (Variation.slice_eq he).deriv
  · intro r hr
    obtain ⟨G,e,h,he⟩ := patches r hr
    apply (G.second_cont h.mem h.smooth h.regular).congr_of_eventuallyEq
    filter_upwards [eventually_eventually_nhds.mpr he] with p hp
    exact (Variation.slice_eq hp).deriv.deriv_eq

end PseudoRiemannian.Penrose
