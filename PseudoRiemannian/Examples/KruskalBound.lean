import PseudoRiemannian.Examples.KruskalCauchy
import PseudoRiemannian.Examples.KruskalTrapped
import PseudoRiemannian.Examples.KruskalRicci

/-! # Quantitative Penrose bounds for the Kruskal sphere -/

namespace PseudoRiemannian.Penrose.KruskalWitness

open PseudoRiemannian.Penrose.C4Metric

/-- The direct Penrose theorem gives an incomplete affinely parametrized null
geodesic from the Kruskal sphere, with initial tangent normalized by `W0`. -/
theorem kruskal_normalized_direct :
    kruskal.NormalizedNullIncompleteness kruskal_lorentz W0 embed embed_isEmbedding
      embed_contMDiff embed_spacelike :=
  kruskal.penrose_normalized_direct kruskal_lorentz W0 embed embed_isEmbedding
    embed_contMDiff embed_spacelike kruskal_timelikeCauchy kruskal_nullRicci kruskal_trapped

/-- The optical Penrose theorem gives the same normalized conclusion. -/
theorem kruskal_normalized_optical :
    kruskal.NormalizedNullIncompleteness kruskal_lorentz W0 embed embed_isEmbedding
      embed_contMDiff embed_spacelike :=
  kruskal.penrose_normalized_optical kruskal_lorentz W0 embed embed_isEmbedding
    embed_contMDiff embed_spacelike kruskal_timelikeCauchy kruskal_nullRicci kruskal_trapped

section NormalizedAffineBound

open TrappedAux
open scoped Manifold
local notation "V" => (Fin 4 → ℝ)
local notation "I" => 𝓘(ℝ, V)
local notation "Iₛ" => 𝓘(ℝ, Fin 2 → ℝ)

/-- The value of the expansion is the same on both normalized future rays. -/
theorem kruskal_normalized_expansion (s : S2) (u : TangentSpace I (embed s))
    (hu : kruskal.form (embed s) u u = 0)
    (hf : kruskal.form (embed s) u (W0.field (embed s)) = -1)
    (hN : ∀ w : TangentSpace Iₛ s,
      kruskal.form (embed s) u (mfderiv Iₛ I embed s w) = 0) :
    -kruskal.form (embed s)
      (kruskal.embeddedMeanCurvature kruskal_lorentz W0 embed embed_isEmbedding
        embed_contMDiff embed_spacelike s) u = -1 / (2 * r0) := by
  let F := kruskal.embeddedVector kruskal_lorentz W0 embed embed_isEmbedding
    embed_contMDiff embed_spacelike s
  obtain ⟨v, rfl⟩ := F.surjective u
  have hv := (kruskal.embeddedSurface_futureNormal_iff kruskal_lorentz W0 embed
    embed_isEmbedding embed_contMDiff embed_spacelike s v).mpr
      ⟨hu, hf.trans_lt (by norm_num), hN⟩
  have hx : KE.point s ∈ dom := sphereCoord_mem s
  have hρ : rho2 (KE.point s) = 1 := rho2_sphereCoord s
  let n (b : Bool) := Kv (sgn b) (KE.point s)
  let g := KA.atlas.chart (KE.index s)
  have hn (b : Bool) : g.IsNull (KE.point s) (n b) := by
    show (KA.atlas.chart (KE.index s)).inner (KE.point s) (n b) (n b) = 0
    rw [KE_chart_inner s hx]
    exact kG_K_K hρ (sgn_sq b)
  have hpair (b : Bool) : kruskal.form (embed s) (F (n b)) (W0.field (embed s)) =
      -kF (KE.point s) := by
    change kG (sphereCoord s) (coordinateLift (chartAt V (KL.index s))
      (sphereCoord s) (n b)) e0 = _
    rw [coordinateLift_eq _ (sphereCoord_mem s)]
    exact kG_K_e0 _
  have hnFuture (b : Bool) : (KA.coframe (KE.index s)).IsFutureDirected (KE.point s) (n b) :=
    (kruskal.embeddedVector_future kruskal_lorentz W0 embed embed_isEmbedding
      embed_contMDiff embed_spacelike s (n b)).mpr
      ((hpair b).trans_lt (neg_neg_of_pos (kF_pos (embed s))))
  have hnNormal (b : Bool) (i : Fin 2) :
      g.inner (KE.point s) (n b) (KE.tangent s s i) = 0 := by
    have h := KE_K_normal s (sgn b) (KE_mem_target s) i
    rw [KE_param_centre s] at h
    exact h
  have htrans : g.inner (KE.point s) (n false) (n true) ≠ 0 := by
    change (KA.atlas.chart (KE.index s)).inner (KE.point s) _ _ ≠ 0
    rw [KE_chart_inner s hx]
    change kG (KE.point s) (Kv (-1) (KE.point s)) (Kv 1 (KE.point s)) ≠ 0
    rw [kG_Km_Kp hρ]
    have hpos : 0 < kF (KE.point s) := kF_pos (embed s)
    linarith
  have hscale (b : Bool) (h : g.inner (KE.point s) v (n b) = 0) :
      KE.expansionIn s v = -1 / (2 * r0) := by
    obtain ⟨c, _, hc⟩ := parallel_null (KA.coframe (KE.index s))
      (chart_domain_mem s hx) hv.1 (hn b) hv.2.1 (hnFuture b) h
    have hc' : c * -kF (KE.point s) = -1 := by
      calc
        c * -kF (KE.point s) =
            kruskal.form (embed s) (F (c • n b)) (W0.field (embed s)) := by
              rw [map_smul, map_smul, smul_apply, smul_eq_mul, hpair b]
        _ = -1 := by rw [← hc]; exact hf
    have h0 : KE.point s 0 = 1 / 2 := by rw [KE_point]; simp [sphereCoord, T₀]
    have hF : kF (KE.point s) = 4 * Real.exp (-r0) / r0 := by
      rw [kF, kr_sphere h0 hρ]
    have hc'' : c = (kF (KE.point s))⁻¹ := by
      rw [← one_div]
      have hpos : 0 < kF (KE.point s) := kF_pos (embed s)
      apply (eq_div_iff hpos.ne').2
      linarith only [hc']
    rw [hc, KE.expansionIn_smul, hc'', hF]
    change (4 * Real.exp (-r0) / r0)⁻¹ * KE.expansionIn s (Kv (sgn b) (KE.point s)) = _
    rw [KE_expansion]
    field_simp [r0_pos.ne', (Real.exp_pos (-r0)).ne']; ring
  have hexp := kruskal.embeddedSurface_expansion_eq kruskal_lorentz W0 embed
    embed_isEmbedding embed_contMDiff embed_spacelike s v hN
  apply hexp.symm.trans
  rcases screen_dichotomy (chart_domain_mem s hx) (n false) (n true) (KE.tangent s s)
      (hn false) (hn true) htrans (hnNormal false) (hnNormal true)
      (KE.orthonormal s) hv.1 hv.2.2 with h | h
  · exact hscale false h
  · exact hscale true h

/-- A normalized future null geodesic from the sphere with an inextendible
affine endpoint in `(0, 4 * r0]`, where `r0` is the sphere's areal radius. -/
def KruskalBoundedRay : Prop :=
    ∃ (s : S2) (u : TangentSpace I (embed s)), u ≠ 0 ∧
      kruskal.form (embed s) u u = 0 ∧ kruskal.form (embed s) u (W0.field (embed s)) = -1 ∧
      (∀ w : TangentSpace Iₛ s, kruskal.form (embed s) u (mfderiv Iₛ I embed s w) = 0) ∧
      ∃ T ∈ Set.Ioc 0 (4 * r0), ∃ γ : ℝ → KM,
        γ 0 = embed s ∧ mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) = u ∧
        (∀ t ∈ Set.Ico 0 T, kruskal.FutureNullGeodesicAt W0 γ t) ∧
        ¬ ∃ η : ℝ → KM, (∀ t ∈ Set.Icc 0 T, kruskal.FutureNullGeodesicAt W0 η t) ∧
            Set.EqOn η γ (Set.Ico 0 T)

theorem kruskal_affine_bound_of_normalized
    (h : kruskal.NormalizedNullIncompleteness kruskal_lorentz W0 embed embed_isEmbedding
      embed_contMDiff embed_spacelike) : KruskalBoundedRay := by
  obtain ⟨s, u, hne, hn, hf, ho, θ, hθ, _, T, hT, γ, hp, hv, hg, he⟩ := h
  have hθ' := hθ.trans (kruskal_normalized_expansion s u hn hf ho)
  have hbound : -2 / θ = 4 * r0 := by
    rw [hθ']
    field_simp [r0_pos.ne']; ring
  rw [hbound] at hT
  exact ⟨s, u, hne, hn, hf, ho, T, hT, γ, hp, hv, hg, he⟩

/-- Direct comparison gives the explicit affine bound for the Kruskal sphere. -/
theorem kruskal_affine_bound_direct : KruskalBoundedRay :=
  kruskal_affine_bound_of_normalized kruskal_normalized_direct

/-- Optical comparison gives the explicit affine bound for the Kruskal sphere. -/
theorem kruskal_affine_bound_optical : KruskalBoundedRay :=
  kruskal_affine_bound_of_normalized kruskal_normalized_optical

end NormalizedAffineBound

end PseudoRiemannian.Penrose.KruskalWitness
