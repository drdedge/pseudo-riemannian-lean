import PseudoRiemannian.Examples.KruskalTrapped

/-! # Two explicit observer-normalized null normals on the Kruskal sphere -/

noncomputable section

namespace PseudoRiemannian.Penrose.KruskalWitness

open Bundle TrappedAux
open scoped Manifold

local notation "I" => 𝓘(ℝ, Fin 4 → ℝ)
local notation "Isph" => 𝓘(ℝ, Fin 2 → ℝ)

/-- The areal radius lies strictly inside the horizon. -/
theorem r0_lt_one : r0 < 1 := by
  have h : kf r0 = -1 / 4 := kf_rK (by norm_num)
  rw [kf] at h
  by_contra! hle
  have hnonneg := mul_nonneg (sub_nonneg.mpr hle) (Real.exp_pos r0).le
  linarith

/-- Divide each radial null vector by its positive observer energy. -/
def sphereNormal (s : S2) (b : Bool) : TangentSpace I (embed s) :=
  (kF (sphereCoord s))⁻¹ • Kv (sgn b) (sphereCoord s)

/-- Each representative meets the three hypotheses of normalized trapping. -/
theorem sphereNormal_spec (s : S2) (b : Bool) :
    kruskal.form (embed s) (sphereNormal s b) (sphereNormal s b) = 0 ∧
    kruskal.form (embed s) (sphereNormal s b) (W0.field (embed s)) = -1 ∧
    ∀ w : TangentSpace Isph s,
      kruskal.form (embed s) (sphereNormal s b) (mfderiv Isph I embed s w) = 0 := by
  have hp : 0 < kF (sphereCoord s) := kF_pos (embed s)
  have hρ := rho2_sphereCoord s
  constructor
  · change kG (sphereCoord s)
      ((kF (sphereCoord s))⁻¹ • Kv (sgn b) (sphereCoord s))
      ((kF (sphereCoord s))⁻¹ • Kv (sgn b) (sphereCoord s)) = 0
    rw [map_smul, map_smul, smul_apply, kG_K_K hρ (sgn_sq b), smul_zero, smul_zero]
  constructor
  · change kG (sphereCoord s)
      ((kF (sphereCoord s))⁻¹ • Kv (sgn b) (sphereCoord s)) e0 = -1
    rw [map_smul, smul_apply, smul_eq_mul, kG_K_e0, mul_neg, inv_mul_cancel₀ hp.ne']
  · intro w
    let v : Fin 4 → ℝ := mfderiv Isph I embed s w
    have hw := (embed_tangent_iff s v).mp ⟨w, rfl⟩
    change kG (sphereCoord s)
      ((kF (sphereCoord s))⁻¹ • Kv (sgn b) (sphereCoord s)) v = 0
    rw [map_smul, smul_apply, smul_eq_mul]
    apply mul_eq_zero_of_right
    exact kG_K_tan hρ (sgn b) hw.1 hw.2

/-- The two future null directions remain distinct after normalization. -/
theorem sphereNormal_ne (s : S2) : sphereNormal s false ≠ sphereNormal s true := by
  have hp : 0 < kF (sphereCoord s) := kF_pos (embed s)
  intro he
  have h : Kv (-1) (sphereCoord s) = Kv 1 (sphereCoord s) :=
    smul_right_injective _ (inv_ne_zero hp.ne') he
  have hpair := kG_Km_Kp (rho2_sphereCoord s)
  rw [h, kG_K_K (rho2_sphereCoord s) (show (1 : ℝ) ^ 2 = 1 by norm_num)] at hpair
  linarith

/-- At every point the normalized trapping test has two distinct witnesses. -/
theorem exists_two_normalized_normals (s : S2) :
    ∃ u v : TangentSpace I (embed s), u ≠ v ∧
      ∀ n : TangentSpace I (embed s), n = u ∨ n = v →
        kruskal.form (embed s) n n = 0 ∧
        kruskal.form (embed s) n (W0.field (embed s)) = -1 ∧
        (∀ w : TangentSpace Isph s,
          kruskal.form (embed s) n (mfderiv Isph I embed s w) = 0) ∧
        -kruskal.form (embed s) (kruskal.embeddedMeanCurvature kruskal_lorentz W0
          embed embed_isEmbedding embed_contMDiff embed_spacelike s) n < 0 := by
  refine ⟨_, _, sphereNormal_ne s, ?_⟩
  intro n hn
  obtain ⟨b, rfl⟩ : ∃ b, n = sphereNormal s b := by
    rcases hn with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨hn, hf, ho⟩ := sphereNormal_spec s b
  exact ⟨hn, hf, ho, kruskal_trapped s _ hn hf ho⟩

end PseudoRiemannian.Penrose.KruskalWitness

end
