import PseudoRiemannian.Examples.FLRWTrapped

/-! # Signed observer-normalized expansions on the contracting FLRW sphere -/

noncomputable section

namespace PseudoRiemannian.Penrose.FLRWWitness

open Bundle TrappedAux
open scoped Manifold

local notation "V" => (Fin 4 → ℝ)
local notation "I" => 𝓘(ℝ, V)
local notation "Isph" => 𝓘(ℝ, Fin 2 → ℝ)

/-- At time −1 the scale factor is one. The outward (true) and inward (false)
vectors have spatial components x/2 and −x/2 on the radius-two sphere. -/
def sphereNormal (s : S2) (b : Bool) : TangentSpace I (embed s) :=
  Kv (sgn b) (sphereCoord s)

/-- The two radial vectors are already normalized by the comoving observer. -/
theorem sphereNormal_spec (s : S2) (b : Bool) :
    flrw.form (embed s) (sphereNormal s b) (sphereNormal s b) = 0 ∧
    flrw.form (embed s) (sphereNormal s b) (W0.field (embed s)) = -1 ∧
    ∀ w : TangentSpace Isph s,
      flrw.form (embed s) (sphereNormal s b) (mfderiv Isph I embed s w) = 0 := by
  have ht : sphereCoord s 0 = -1 := by simp [sphereCoord, t₀]
  refine ⟨fG_K_K ht (rho2_sphereCoord s) (sgn_sq b), fG_K_e0 (sphereCoord s) (sgn b), ?_⟩
  intro w
  let v : V := mfderiv Isph I embed s w
  have hw := (embed_tangent_iff s v).mp ⟨w, rfl⟩
  change fG (sphereCoord s) (Kv (sgn b) (sphereCoord s)) v = 0
  apply fG_K_tan ht (sgn b) hw.1
  simp only [sphereCoord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  linear_combination R₀ * hw.2

/-- Transfer the chart trace to exactly the mean curvature pairing in the hypothesis. -/
theorem sphereNormal_expansion (s : S2) (b : Bool) :
    -flrw.form (embed s) (flrw.embeddedMeanCurvature flrw_lorentz W0
      embed embed_isEmbedding embed_contMDiff embed_spacelike s) (sphereNormal s b) =
        if b then -1 / 3 else -7 / 3 := by
  have hl : flrw.embeddedVector flrw_lorentz W0 embed embed_isEmbedding
      embed_contMDiff embed_spacelike s (Kv (sgn b) (KE.point s)) = sphereNormal s b :=
    coordinateLift_eq (KL.index s) (sphereCoord_mem s) (Kv (sgn b) (sphereCoord s))
  have ho := (sphereNormal_spec s b).2.2
  rw [← hl] at ho ⊢
  rw [← flrw.embeddedSurface_expansion_eq flrw_lorentz W0 embed embed_isEmbedding
    embed_contMDiff embed_spacelike s _ ho]
  change KE.expansionIn s (Kv (sgn b) (KE.point s)) = _
  rw [KE_expansion]
  cases b <;> norm_num [sgn]

theorem sphereNormal_ne (s : S2) : sphereNormal s true ≠ sphereNormal s false := by
  intro he
  have h := (sphereNormal_spec s true).1
  have hp : flrw.form (embed s) (sphereNormal s false) (sphereNormal s true) = -2 :=
    fG_Km_Kp (x := sphereCoord s) (by simp [sphereCoord, t₀]) (rho2_sphereCoord s)
  rw [← he, h] at hp
  norm_num at hp

/-- Both normalized null normals exist at every point. In outward, inward
order their expansions are −1/3 and −7/3. -/
theorem exists_two_normalized_normals (s : S2) :
    ∃ u v : TangentSpace I (embed s), u ≠ v ∧
      (∀ n : TangentSpace I (embed s), n = u ∨ n = v →
        flrw.form (embed s) n n = 0 ∧
        flrw.form (embed s) n (W0.field (embed s)) = -1 ∧
        ∀ w : TangentSpace Isph s,
          flrw.form (embed s) n (mfderiv Isph I embed s w) = 0) ∧
      -flrw.form (embed s) (flrw.embeddedMeanCurvature flrw_lorentz W0
        embed embed_isEmbedding embed_contMDiff embed_spacelike s) u = -1 / 3 ∧
      -flrw.form (embed s) (flrw.embeddedMeanCurvature flrw_lorentz W0
        embed embed_isEmbedding embed_contMDiff embed_spacelike s) v = -7 / 3 := by
  refine ⟨_, _, sphereNormal_ne s, ?_, sphereNormal_expansion s true,
    sphereNormal_expansion s false⟩
  rintro n (rfl | rfl)
  · exact sphereNormal_spec s true
  · exact sphereNormal_spec s false

end PseudoRiemannian.Penrose.FLRWWitness

end
