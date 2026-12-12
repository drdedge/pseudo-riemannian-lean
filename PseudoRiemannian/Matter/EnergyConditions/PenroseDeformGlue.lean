import PseudoRiemannian.Matter.EnergyConditions.PenroseOrientation
import PseudoRiemannian.Matter.EnergyConditions.PenroseVariationProfiles

/-!
# Gluing the energy of local screen variations

The global energy is defined using any covering chart. Its two-sided
germs are determined by the local variation maps, even at the endpoints.
The central geodesic determines the future orientation of nearby timelike
competitors. No hypothesis about the energy or its derivatives is needed.
-/

namespace PseudoRiemannian.Penrose.SplitAtlas

open Set Filter Topology
open scoped ContDiff

variable {X : Type*} [TopologicalSpace X] {ι : Type*} (A : SplitAtlas X ι)
  {K : Type*} {N : NullData A K} {a : K} {C : Set (ℝ × X)} {γ : ℝ → ℝ × X}
  {T : ℝ} {R B : ℝ → ℝ} {c : ℝ → ℝ → ℝ × X}

private noncomputable def speed (c : ℝ → ℝ → ℝ × X) (ε t : ℝ) : ℝ :=
  let i := (A.cover (c ε t)).choose
  let z := A.coord i ∘ c ε
  (A.atlas.chart i).inner (z t) (deriv z t) (deriv z t) / 2

private theorem speed_eq {ε t : ℝ} {i : ι} (hc : ContinuousAt (c ε) t)
    (hi : c ε t ∈ (A.coord i).source) (hd : ContDiffAt ℝ 1 (A.coord i ∘ c ε) t) :
    let z := A.coord i ∘ c ε
    A.speed c ε t = (A.atlas.chart i).inner (z t) (deriv z t) (deriv z t) / 2 := by
  let j := (A.cover (c ε t)).choose
  have hj : c ε t ∈ (A.coord j).source := (A.cover (c ε t)).choose_spec
  have hv := (A.change_velocity hc hi hj hd).2
  intro z
  change (A.atlas.chart j).inner (A.coord j (c ε t)) (deriv (A.coord j ∘ c ε) t)
    (deriv (A.coord j ∘ c ε) t) / 2 = _
  rw [hv, ← A.change i j _ hi hj]
  exact congrArg (· / 2) (inner_mulVec_transition (A.atlas.transition i j)
    (A.overlap i j _ hi hj) (deriv z t) (deriv z t))

private theorem slice_tangent {ε t : ℝ} {i : ι} {G : Variation 2 4}
    (hp : ![t,ε] ∈ G.domain) (hs : G.Regular 3)
    (hpch : ∀ᶠ p : ℝ × ℝ in 𝓝 (ε,t), c p.1 p.2 ∈ (A.coord i).source ∧
      G.point ![p.2,p.1] = A.coord i (c p.1 p.2)) :
    ContinuousAt (c ε) t ∧ ContDiffAt ℝ 1 (A.coord i ∘ c ε) t ∧
      deriv (A.coord i ∘ c ε) t = G.vel 0 ![t,ε] := by
  let line (u : ℝ) : Fin 2 → ℝ := ![u,ε]
  have hline : ContDiff ℝ 1 line := by
    apply contDiff_pi.mpr
    intro j
    fin_cases j
    · exact contDiff_id
    · exact contDiff_const
  have hd : HasDerivAt line (Pi.single 0 1) t := by
    apply hasDerivAt_pi.mpr
    intro j
    fin_cases j
    · simpa [line, Pi.single_apply] using hasDerivAt_id' t
    · simpa [line, Pi.single_apply] using hasDerivAt_const t ε
  have hev : ∀ᶠ u in 𝓝 t, c ε u ∈ (A.coord i).source ∧
      G.point (line u) = A.coord i (c ε u) :=
    (show Tendsto (fun u => (ε,u)) (𝓝 t) (𝓝 (ε,t)) from
      (continuous_const.prodMk continuous_id).continuousAt).eventually hpch
  have he : A.coord i ∘ c ε =ᶠ[𝓝 t] G.point ∘ line :=
    hev.mono fun u hu => hu.2.symm
  have hc : ContDiffAt ℝ 1 (A.coord i ∘ c ε) t :=
    (((G.contDiffOn_point (hs.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3))).contDiffAt
      (G.isOpen_domain.mem_nhds hp)).comp t (f := line) hline.contDiffAt).congr_of_eventuallyEq he
  refine ⟨?_, hc, ?_⟩
  · have hci := (A.coord i).continuousAt_symm ((A.coord i).map_source hev.self_of_nhds.1)
    exact (hci.comp (f := A.coord i ∘ c ε) hc.continuousAt).congr_of_eventuallyEq
      (hev.mono fun u hu => ((A.coord i).left_inv hu.1).symm)
  · refine HasDerivAt.deriv ?_
    apply HasDerivAt.congr_of_eventuallyEq _ he
    apply hasDerivAt_pi.mpr
    intro μ
    exact (differentiableAt_of_contDiffOn G.isOpen_domain hp (by norm_num) (hs μ)).hasFDerivAt.comp_hasDerivAt t hd

private theorem central_future (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    (hT : 0 < T) (h : N.Segment a γ T) (hbase : EqOn (c 0) γ (Icc 0 T))
    {r : ℝ} (hr : r ∈ Icc 0 T) {i : ι} (hi : c 0 r ∈ (A.coord i).source)
    (hd : ContDiffAt ℝ 1 (A.coord i ∘ c 0) r) :
    (A.coframe i).IsFutureDirected (A.coord i (c 0 r)) (deriv (A.coord i ∘ c 0) r) := by
  have hγ : γ r ∈ (A.coord i).source := by rwa [← hbase hr]
  have hc1 := (hd.differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt (s := Icc 0 T)
  have hc2 := (((h.2.2 r hr).2 i hγ).1.differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt
    (s := Icc 0 T)
  have he : HasDerivWithinAt (A.coord i ∘ c 0) (deriv (A.coord i ∘ γ) r) (Icc 0 T) r :=
    hc2.congr (fun _ hu => congrArg (A.coord i) (hbase hu)) (congrArg (A.coord i) (hbase hr))
  have hu := uniqueDiffOn_Icc hT r hr
  rw [hbase hr, ← hc1.derivWithin hu, he.derivWithin hu]
  exact A.segment_future ht hc N a γ T h r hr i hγ

private def goodSlice (c : ℝ → ℝ → ℝ × X) (p : ℝ × ℝ) : Prop :=
  ContinuousAt (c p.1) p.2 ∧ ∀ j, c p.1 p.2 ∈ (A.coord j).source →
    let z := A.coord j ∘ c p.1
    ContDiffAt ℝ 1 z p.2 ∧
      (A.speed c p.1 p.2 < 0 → (A.coframe j).IsFutureDirected (z p.2) (deriv z p.2)) ∧
      A.speed c p.1 p.2 = (A.atlas.chart j).inner (z p.2) (deriv z p.2) (deriv z p.2) / 2

private theorem goodSlice_of_chart (ht : A.TimelikeLines) {ε t : ℝ} {i : ι}
    (hc : ContinuousAt (c ε) t) (hi : c ε t ∈ (A.coord i).source)
    (hd : ContDiffAt ℝ 1 (A.coord i ∘ c ε) t)
    (hf : (A.coframe i).IsFutureDirected (A.coord i (c ε t)) (deriv (A.coord i ∘ c ε) t)) :
    A.goodSlice c (ε,t) := by
  refine ⟨hc, fun j hj => ?_⟩
  have hdj := (A.change_velocity hc hi hj hd).1
  refine ⟨hdj, ?_, A.speed_eq hc hj hdj⟩
  intro hn
  have he := A.speed_eq hc hi hd
  have htneg : (A.atlas.chart i).IsTimelike (A.coord i (c ε t)) (deriv (A.coord i ∘ c ε) t) := by
    change A.speed c ε t < 0 at hn
    rw [he] at hn
    unfold MetricField.IsTimelike
    simpa only [Function.comp_apply] using (show
      (A.atlas.chart i).inner ((A.coord i ∘ c ε) t) (deriv (A.coord i ∘ c ε) t)
      (deriv (A.coord i ∘ c ε) t) < 0 by linarith only [hn])
  exact ((A.futureTimelikeAt_of_chart ht hc hi hd htneg hf).2 j hj).2.2

private theorem local_profile (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    (hT : 0 < T) (h : N.Segment a γ T) (hbase : EqOn (c 0) γ (Icc 0 T))
    {r : ℝ} (hr : r ∈ Icc 0 T) {i : ι} {G : Variation 2 4}
    (hg : G.ambient = A.atlas.chart i)
    (hpch : ∀ᶠ p : ℝ × ℝ in 𝓝 ((0 : ℝ),r), c p.1 p.2 ∈ (A.coord i).source ∧
      G.point ![p.2,p.1] = A.coord i (c p.1 p.2))
    (hm : ![r,0] ∈ G.domain) (hs : G.Regular 3) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 ((0 : ℝ),r), A.goodSlice c p ∧ A.speed c p.1 p.2 = G.energy 0 ![p.2,p.1] := by
  let σ : ℝ × ℝ → Fin 2 → ℝ := fun p => ![p.2,p.1]
  have hσ : Continuous σ := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact continuous_snd
    · exact continuous_fst
  let w (p : ℝ × ℝ) := ∑ μ, (A.coframe i).coframe (G.point (σ p)) 0 μ * G.vel 0 (σ p) μ
  have hx : G.point ![r,0] ∈ (A.atlas.chart i).domain := hg ▸ G.maps hm
  have hw : ContinuousAt w ((0 : ℝ),r) := by
    have hpt := (G.differentiableAt_point hm (by norm_num) hs).continuousAt
    refine tendsto_finsetSum _ fun μ _ => ?_
    have hrow := ((hc i μ).continuousAt ((A.atlas.chart i).isOpen_domain.mem_nhds hx)).comp hpt
    have hvel := (G.differentiableAt_tangent hm (by norm_num) hs 0 μ).continuousAt
    exact (hrow.mul hvel).comp (f := σ) (x := ((0 : ℝ),r)) hσ.continuousAt
  have hw0 : 0 < w (0,r) := by
    obtain ⟨_,hd,hv⟩ := A.slice_tangent hm hs hpch
    have hdir := A.central_future ht hc hT h hbase hr hpch.self_of_nhds.1 hd
    rw [hv, ← hpch.self_of_nhds.2] at hdir
    exact hdir
  have hmem : ∀ᶠ p in 𝓝 ((0 : ℝ),r), σ p ∈ G.domain :=
    hσ.continuousAt (G.isOpen_domain.mem_nhds hm)
  filter_upwards [eventually_eventually_nhds.mpr hpch, hmem,
    continuousAt_const.eventually_lt hw hw0] with p hpc hmp hwp
  obtain ⟨hct,hd,hv⟩ := A.slice_tangent hmp hs hpc
  obtain ⟨hi,he⟩ := hpc.self_of_nhds
  constructor
  · apply A.goodSlice_of_chart ht hct hi hd
    rw [hv, ← he]
    exact hwp
  · rw [A.speed_eq hct hi hd, hv]
    unfold Variation.energy Variation.pair
    rw [hg, he]
    simp only [Function.comp_apply, div_eq_mul_inv, one_mul, mul_comm]

/-- Construct the global profile from local geometric data. The deformed
curves themselves must agree across patches. No gluing of velocities,
energy functions or choices of time orientation is assumed. -/
theorem profileFamily_of_local (ht : A.TimelikeLines) (hc : A.ContinuousTimeCoframe)
    (hT : 0 < T) (h : N.Segment a γ T)
    (hend : ∀ᶠ ε in 𝓝 (0 : ℝ), c ε 0 ∈ C ∧ c ε T = γ T)
    (hbase : EqOn (c 0) γ (Icc 0 T))
    (hpatch : ∀ r ∈ Icc 0 T, ∃ (i : ι) (G : Variation 2 4) (e : Fin 4 → ℝ),
      G.ambient = A.atlas.chart i ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 ((0 : ℝ),r), c p.1 p.2 ∈ (A.coord i).source ∧
        G.point ![p.2,p.1] = A.coord i (c p.1 p.2)) ∧
      G.LinearProfile r T (R r) B e) : A.ProfileFamily C γ T R B := by
  refine ⟨c, A.speed c, ⟨hend, ?_⟩, hbase, ?_⟩
  · apply uniform_variation_parameter (P := A.goodSlice c)
    intro r hr
    obtain ⟨i,G,e,hg,hp,hf⟩ := hpatch r hr
    exact (A.local_profile ht hc hT h hbase hr hg hp hf.mem hf.regular).mono fun _ h => h.1
  · intro r hr
    obtain ⟨i,G,e,hg,hp,hf⟩ := hpatch r hr
    refine ⟨i,G,e,hg,hp,hf,?_⟩
    exact (A.local_profile ht hc hT h hbase hr hg hp hf.mem hf.regular).mono fun _ h => h.2

end PseudoRiemannian.Penrose.SplitAtlas
