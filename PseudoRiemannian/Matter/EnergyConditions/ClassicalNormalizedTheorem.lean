import PseudoRiemannian.Matter.EnergyConditions.ClassicalNormalizedExpansion
import PseudoRiemannian.Matter.EnergyConditions.ClassicalRayRescale
import PseudoRiemannian.Matter.EnergyConditions.PenroseClassical

/-!
# Penrose incompleteness with fixed affine normalization

The same observer W fixes the scale in the expansion test, the affine
lifetime bound and the actual initial tangent of the incomplete geodesic.
-/

namespace PseudoRiemannian.Penrose.C4Metric

open Set
open scoped Manifold ContDiff

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)
local notation "Iₘ" => 𝓘(ℝ, V)
local notation "Iₛ" => 𝓘(ℝ, B)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold Iₘ ∞ M]
  {S : Type*} [TopologicalSpace S] [ChartedSpace B S] [IsManifold Iₛ 3 S]
  (g : C4Metric M) (hg : LorentzSignature g.form) (W : g.TimeOrientation)
  (embed : S → M) (he : Topology.IsEmbedding embed) (hr : ContMDiff Iₛ Iₘ 3 embed)
  (hpos : g.Spacelike embed)

/-- The future null normal starts with g(u,W) = −1. -/
def NormalizedNullIncompleteness : Prop :=
  ∃ (s : S) (u : TangentSpace Iₘ (embed s)), u ≠ 0 ∧
    g.form (embed s) u u = 0 ∧ g.form (embed s) u (W.field (embed s)) = -1 ∧
    (∀ w : TangentSpace Iₛ s, g.form (embed s) u (mfderiv Iₛ Iₘ embed s w) = 0) ∧
    ∃ θ : ℝ, θ = -g.form (embed s) (g.embeddedMeanCurvature hg W embed he hr hpos s) u ∧
      θ < 0 ∧ ∃ T ∈ Ioc 0 (-2 / θ), ∃ γ : ℝ → M,
        γ 0 = embed s ∧ mfderiv 𝓘(ℝ, ℝ) Iₘ γ 0 (1 : ℝ) = u ∧
        (∀ t ∈ Ico 0 T, g.FutureNullGeodesicAt W γ t) ∧
        ¬ ∃ η : ℝ → M, (∀ t ∈ Icc 0 T, g.FutureNullGeodesicAt W η t) ∧ EqOn η γ (Ico 0 T)

omit [IsManifold Iₘ ∞ M] in
private theorem scaled_velocity {γ : ℝ → M} {r : ℝ}
    (hc : ContMDiffAt 𝓘(ℝ, ℝ) Iₘ 2 γ 0) :
    mfderiv 𝓘(ℝ, ℝ) Iₘ (fun t => γ (r * t)) 0 (1 : ℝ) =
      r • mfderiv 𝓘(ℝ, ℝ) Iₘ γ 0 (1 : ℝ) := by
  let f := fun t : ℝ => r * t
  have he : f 0 = 0 := mul_zero r
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f 0 :=
    (hasDerivAt_const_mul r).differentiableAt.mdifferentiableAt
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) Iₘ γ (f 0) := he.symm ▸ hc.mdifferentiableAt (by norm_num)
  have hv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f 0 (1 : ℝ) = r := by
    rw [mfderiv_eq_fderiv]
    exact (hasDerivAt_const_mul r).deriv
  change mfderiv _ _ (γ ∘ f) 0 (1 : ℝ) = _
  erw [mfderiv_comp 0 hγ hd, ContinuousLinearMap.comp_apply, hv, he, ← map_smul,
    smul_eq_mul, mul_one]

include hg in
private theorem scaled_ray {γ : ℝ → M} {T r : ℝ} (hr : 0 < r)
    (ha : ∀ t ∈ Ico 0 T, g.FutureNullGeodesicAt W γ t)
    (hx : ¬ ∃ η : ℝ → M, (∀ t ∈ Icc 0 T, g.FutureNullGeodesicAt W η t) ∧ EqOn η γ (Ico 0 T)) :
    (∀ t ∈ Ico 0 (T/r), g.FutureNullGeodesicAt W (fun t => γ (r*t)) t) ∧
    ¬ ∃ η : ℝ → M, (∀ t ∈ Icc 0 (T/r), g.FutureNullGeodesicAt W η t) ∧
      EqOn η (fun t => γ (r*t)) (Ico 0 (T/r)) := by
  constructor
  · intro t ht
    have hrt : r*t ∈ Ico 0 T :=
      ⟨mul_nonneg hr.le ht.1, by rw [mul_comm]; exact (lt_div_iff₀ hr).mp ht.2⟩
    have h := (g.nullArc_iff_futureNullGeodesicAt hg W γ 0 (r*t)).mpr
      (fun u hu => ha u ⟨hu.1, hu.2.trans_lt hrt.2⟩)
    have h' := h.rescale hr
    rw [zero_div, mul_div_cancel_left₀ _ hr.ne'] at h'
    exact (g.nullArc_iff_futureNullGeodesicAt hg W _ _ _).mp h' t ⟨ht.1,le_rfl⟩
  · rintro ⟨η,hη,he⟩
    apply hx
    refine ⟨fun t => η (r⁻¹*t),?_,?_⟩
    · apply (g.nullArc_iff_futureNullGeodesicAt hg W _ _ _).mp
      simpa only [zero_div, zero_mul, div_inv_eq_mul, div_mul_cancel₀ _ hr.ne'] using
        ((g.nullArc_iff_futureNullGeodesicAt hg W η 0 (T/r)).mpr hη).rescale (inv_pos.mpr hr)
    · intro t ht
      have h : r⁻¹*t ∈ Ico 0 (T/r) := by
        rw [mul_comm, ← div_eq_mul_inv]
        exact ⟨div_nonneg ht.1 hr.le, (div_lt_div_iff_of_pos_right hr).mpr ht.2⟩
      exact (he h).trans (congrArg γ (mul_inv_cancel_left₀ hr.ne' t))

attribute [local irreducible] embeddedMeanCurvature

theorem normalizedNullIncompleteness_iff :
    g.NormalizedNullIncompleteness hg W embed he hr hpos ↔
    g.TangentNullIncompleteness hg W embed he hr hpos := by
  constructor
  · rintro ⟨s,u,hu,hn,hf,ho,h⟩
    exact ⟨s,u,hu,hn,hf.trans_lt (by norm_num),ho,h⟩
  rintro ⟨s,u,hu,hn,hf,ho,θ,hθ,hneg,T,hT,γ,hp,hv,ha,hx⟩
  obtain ⟨r,⟨hr',hnorm⟩,_⟩ := g.normalize_future W hf
  refine ⟨s,r • u,smul_ne_zero hr'.ne' hu,?_,hnorm,?_,r*θ,?_,mul_neg_of_pos_of_neg hr' hneg,
    T/r,⟨div_pos hT.1 hr',?_⟩,fun t => γ (r*t),by simpa only [mul_zero] using hp,?_,?_⟩
  · rw [map_smul, map_smul, smul_apply, hn, smul_zero, smul_zero]
  · intro w
    rw [map_smul, smul_apply, ho w, smul_zero]
  · rw [hθ, map_smul, smul_eq_mul, mul_neg]
  · refine (div_le_div_of_nonneg_right hT.2 hr'.le).trans_eq ?_
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · exact (scaled_velocity (r := r) (ha 0 ⟨le_rfl,hT.1⟩).1).trans (congrArg (r • ·) hv)
  · exact g.scaled_ray hg W hr' ha hx

variable [T2Space M] [SecondCountableTopology M] [PreconnectedSpace M]
  [Nonempty S] [CompactSpace S] {C : Set M} [NoncompactSpace C]
  (hC : g.TimelikeCauchy W C)
  (hn : g.NullRicciConvergence)
  (htrap : g.NegativeNormalizedExpansions hg W embed he hr hpos)

include hC hn htrap

/-- The direct comparison with both input and output normalized against W. -/
theorem penrose_normalized_direct : g.NormalizedNullIncompleteness hg W embed he hr hpos :=
  (g.normalizedNullIncompleteness_iff hg W embed he hr hpos).mpr
    (g.penrose_direct hg W embed he hr hpos hC hn
      ((g.normalizedExpansions_iff_past hg W embed he hr hpos).mp htrap))

/-- The optical comparison with both input and output normalized against W. -/
theorem penrose_normalized_optical : g.NormalizedNullIncompleteness hg W embed he hr hpos :=
  (g.normalizedNullIncompleteness_iff hg W embed he hr hpos).mpr
    (g.penrose_optical hg W embed he hr hpos hC hn
      ((g.normalizedExpansions_iff_past hg W embed he hr hpos).mp htrap))

end PseudoRiemannian.Penrose.C4Metric
