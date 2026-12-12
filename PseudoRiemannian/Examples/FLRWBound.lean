import PseudoRiemannian.Examples.FLRWCauchy
import PseudoRiemannian.Examples.FLRWNormals
import PseudoRiemannian.Examples.FLRWRicci

/-! # Quantitative Penrose bounds for the trapped sphere in contracting dust FLRW -/

namespace PseudoRiemannian.Penrose.FLRWWitness

open PseudoRiemannian.Penrose.C4Metric TrappedAux
open scoped Manifold

local notation "V" => (Fin 4 → ℝ)
local notation "I" => 𝓘(ℝ, V)
local notation "Iₛ" => 𝓘(ℝ, Fin 2 → ℝ)

/-- The direct Penrose comparison gives an incomplete null geodesic from the
FLRW sphere with initial tangent normalized against `W0`. -/
theorem flrw_normalized_direct :
    flrw.NormalizedNullIncompleteness flrw_lorentz W0 embed embed_isEmbedding
      embed_contMDiff embed_spacelike :=
  flrw.penrose_normalized_direct flrw_lorentz W0 embed embed_isEmbedding
    embed_contMDiff embed_spacelike flrw_timelikeCauchy flrw_nullRicci flrw_trapped

/-- The optical comparison gives the same normalized conclusion. -/
theorem flrw_normalized_optical :
    flrw.NormalizedNullIncompleteness flrw_lorentz W0 embed embed_isEmbedding
      embed_contMDiff embed_spacelike :=
  flrw.penrose_normalized_optical flrw_lorentz W0 embed embed_isEmbedding
    embed_contMDiff embed_spacelike flrw_timelikeCauchy flrw_nullRicci flrw_trapped

/-- The two normalized radial directions exhaust the future null normals.
Their expansions are `-1/3` outward and `-7/3` inward. -/
theorem flrw_normalized_radial_expansion (s : S2) (u : TangentSpace I (embed s))
    (hu : flrw.form (embed s) u u = 0)
    (hf : flrw.form (embed s) u (W0.field (embed s)) = -1)
    (hN : ∀ w : TangentSpace Iₛ s,
      flrw.form (embed s) u (mfderiv Iₛ I embed s w) = 0) :
    ∃ outward : Bool, u = sphereNormal s outward ∧
      -flrw.form (embed s)
        (flrw.embeddedMeanCurvature flrw_lorentz W0 embed embed_isEmbedding
          embed_contMDiff embed_spacelike s) u = if outward then -1 / 3 else -7 / 3 := by
  let F := flrw.embeddedVector flrw_lorentz W0 embed embed_isEmbedding
    embed_contMDiff embed_spacelike s
  obtain ⟨v, rfl⟩ := F.surjective u
  have hv := (flrw.embeddedSurface_futureNormal_iff flrw_lorentz W0 embed
    embed_isEmbedding embed_contMDiff embed_spacelike s v).mpr
      ⟨hu, hf.trans_lt (by norm_num), hN⟩
  have hx : KE.point s ∈ dom := sphereCoord_mem s
  have h0 : KE.point s 0 = -1 := by rw [KE_point]; simp [sphereCoord, t₀]
  have hρ : rho2 (KE.point s) = 4 := rho2_sphereCoord s
  let n (b : Bool) := Kv (sgn b) (KE.point s)
  let g := KA.atlas.chart (KE.index s)
  have hn (b : Bool) : g.IsNull (KE.point s) (n b) := by
    show (KA.atlas.chart (KE.index s)).inner (KE.point s) (n b) (n b) = 0
    rw [KE_chart_inner s hx]
    exact fG_K_K h0 hρ (sgn_sq b)
  have hpair (b : Bool) : flrw.form (embed s) (F (n b)) (W0.field (embed s)) = -1 := by
    change fG (sphereCoord s) (coordinateLift (chartAt V (KL.index s))
      (sphereCoord s) (n b)) e0 = _
    rw [coordinateLift_eq _ (sphereCoord_mem s)]
    exact fG_K_e0 _ _
  have hnFuture (b : Bool) : (KA.coframe (KE.index s)).IsFutureDirected (KE.point s) (n b) :=
    (flrw.embeddedVector_future flrw_lorentz W0 embed embed_isEmbedding
      embed_contMDiff embed_spacelike s (n b)).mpr
      ((hpair b).trans_lt (by norm_num))
  have hnNormal (b : Bool) (i : Fin 2) :
      g.inner (KE.point s) (n b) (KE.tangent s s i) = 0 := by
    have h := KE_K_normal s (sgn b) (KE_mem_target s) i
    rw [KE_param_centre s] at h
    exact h
  have htrans : g.inner (KE.point s) (n false) (n true) ≠ 0 := by
    change (KA.atlas.chart (KE.index s)).inner (KE.point s) _ _ ≠ 0
    rw [KE_chart_inner s hx]
    change fG (KE.point s) (Kv (-1) (KE.point s)) (Kv 1 (KE.point s)) ≠ 0
    rw [fG_Km_Kp h0 hρ]
    norm_num
  have hscale (b : Bool) (h : g.inner (KE.point s) v (n b) = 0) : v = n b := by
    obtain ⟨c, _, hc⟩ := parallel_null (KA.coframe (KE.index s))
      (chart_domain_mem s hx) hv.1 (hn b) hv.2.1 (hnFuture b) h
    have hc' : c * (-1) = -1 := by
      calc
        c * (-1) = flrw.form (embed s) (F (c • n b)) (W0.field (embed s)) := by
          rw [map_smul, map_smul, smul_apply, smul_eq_mul, hpair b]
        _ = -1 := by rw [← hc]; exact hf
    have hc1 : c = 1 := by linarith only [hc']
    rw [hc, hc1, one_smul]
  obtain ⟨b, hbn⟩ : ∃ b : Bool, v = n b := by
    rcases screen_dichotomy (chart_domain_mem s hx) (n false) (n true) (KE.tangent s s)
        (hn false) (hn true) htrans (hnNormal false) (hnNormal true)
        (KE.orthonormal s) hv.1 hv.2.2 with h | h
    · exact ⟨false, hscale false h⟩
    · exact ⟨true, hscale true h⟩
  have hvb : F v = sphereNormal s b := by
    rw [hbn]
    exact coordinateLift_eq (KL.index s) (sphereCoord_mem s) (Kv (sgn b) (sphereCoord s))
  refine ⟨b, hvb, ?_⟩
  rw [hvb]
  exact sphereNormal_expansion s b

/-- Every normalized future null normal to the sphere has one of the two
expansion values. -/
theorem flrw_normalized_expansion (s : S2) (u : TangentSpace I (embed s))
    (hu : flrw.form (embed s) u u = 0)
    (hf : flrw.form (embed s) u (W0.field (embed s)) = -1)
    (hN : ∀ w : TangentSpace Iₛ s,
      flrw.form (embed s) u (mfderiv Iₛ I embed s w) = 0) :
    let θ := -flrw.form (embed s)
      (flrw.embeddedMeanCurvature flrw_lorentz W0 embed embed_isEmbedding
        embed_contMDiff embed_spacelike s) u
    θ = -1 / 3 ∨ θ = -7 / 3 := by
  obtain ⟨b, _, hb⟩ := flrw_normalized_radial_expansion s u hu hf hN
  cases b
  · exact Or.inr hb
  · exact Or.inl hb

/-- A normalized future null geodesic from the FLRW sphere with a finite
inextendible affine endpoint bounded by `6`, or by `6/7` on the inward ray. -/
def FLRWBoundedRay : Prop :=
  ∃ (s : S2) (u : TangentSpace I (embed s)) (outward : Bool), u ≠ 0 ∧
    u = sphereNormal s outward ∧
    flrw.form (embed s) u u = 0 ∧ flrw.form (embed s) u (W0.field (embed s)) = -1 ∧
    (∀ w : TangentSpace Iₛ s, flrw.form (embed s) u (mfderiv Iₛ I embed s w) = 0) ∧
    ∃ T ∈ Set.Ioc 0 6, (outward = false → T ≤ 6 / 7) ∧ ∃ γ : ℝ → FM,
      γ 0 = embed s ∧ mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) = u ∧
      (∀ t ∈ Set.Ico 0 T, flrw.FutureNullGeodesicAt W0 γ t) ∧
      ¬ ∃ η : ℝ → FM, (∀ t ∈ Set.Icc 0 T, flrw.FutureNullGeodesicAt W0 η t) ∧
        Set.EqOn η γ (Set.Ico 0 T)

theorem flrw_affine_bound_of_normalized
    (h : flrw.NormalizedNullIncompleteness flrw_lorentz W0 embed embed_isEmbedding
      embed_contMDiff embed_spacelike) : FLRWBoundedRay := by
  obtain ⟨s, u, hne, hn, hf, ho, θ, hθ, _, T, hT, γ, hp, hv, hg, he⟩ := h
  obtain ⟨b, hb, hθb⟩ := flrw_normalized_radial_expansion s u hn hf ho
  have hbound : -2 / θ = if b then 6 else 6 / 7 := by
    rw [hθ.trans hθb]
    cases b <;> norm_num
  rw [hbound] at hT
  refine ⟨s, u, b, hne, hb, hn, hf, ho, T, ⟨hT.1, ?_⟩, ?_, γ, hp, hv, hg, he⟩
  · apply hT.2.trans
    cases b <;> norm_num
  · intro h
    simpa [h] using hT.2

/-- The direct Penrose route gives the explicit bound for the FLRW sphere. -/
theorem flrw_affine_bound_direct : FLRWBoundedRay :=
  flrw_affine_bound_of_normalized flrw_normalized_direct

/-- The optical Penrose route gives the explicit bound for the FLRW sphere. -/
theorem flrw_affine_bound_optical : FLRWBoundedRay :=
  flrw_affine_bound_of_normalized flrw_normalized_optical

end PseudoRiemannian.Penrose.FLRWWitness
