import PseudoRiemannian.Examples.FLRWExact

/-!
# Exact affine lifetime of the normalized dust sphere normals

The coordinate solution gives existence on every closed interval shorter
than 3/5. The independent time law excludes a solution through 3/5,
even if only the initial data must agree.
-/

namespace PseudoRiemannian.Penrose.FLRWWitness

open Set TrappedAux
open scoped Manifold

local notation "I" => 𝓘(ℝ, Fin 4 → ℝ)

/-- A solution from either normalized sphere normal cannot reach 3/5. -/
theorem sphere_segment_lt (s : S2) (b : Bool) {L : ℝ} (hL : 0 ≤ L)
    {γ : ℝ → FM} (hp : γ 0 = embed s)
    (hv : mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) = sphereNormal s b)
    (hγ : ∀ r ∈ Icc 0 L, flrw.FutureNullGeodesicAt W0 γ r) :
    L < 3 / 5 := by
  have ht : cosmicTime γ 0 = -1 := by rw [cosmicTime, hp]; rfl
  have hd : deriv (cosmicTime γ) 0 = 1 := by
    have he := time_velocity γ 0 (hγ 0 ⟨le_rfl, hL⟩).1
    erw [he] at hv
    exact (congrFun hv 0).trans (Kv_zero _ _)
  exact affine_parameter_lt hL hγ ht hd

/-- Solvability through a nonnegative affine parameter, for each point and
each of the two future null directions, with fixed observer normalization. -/
theorem sphere_solution_iff (s : S2) (b : Bool) {L : ℝ} (hL : 0 ≤ L) :
    (∃ γ : ℝ → FM, γ 0 = embed s ∧
      mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) = sphereNormal s b ∧
      ∀ r ∈ Icc 0 L, flrw.FutureNullGeodesicAt W0 γ r) ↔ L < 3 / 5 := by
  constructor
  · rintro ⟨γ, hp, hv, hγ⟩
    exact sphere_segment_lt s b hL hp hv hγ
  · intro h
    exact ⟨sphereRay s b, sphereRay_zero s b, sphereRay_velocity s b,
      fun _ hr => sphereRay_geodesic s b (hr.2.trans_lt h)⟩

/-- Every nonextendible normalized solution from this sphere has the
same affine lifetime, whichever direction was selected. -/
theorem sphere_lifetime_eq (s : S2) (b : Bool) {T : ℝ}
    {γ : ℝ → FM} (hp : γ 0 = embed s)
    (hv : mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) = sphereNormal s b)
    (hγ : ∀ r ∈ Ico 0 T, flrw.FutureNullGeodesicAt W0 γ r)
    (hmax : ¬ ∃ η : ℝ → FM, (∀ r ∈ Icc 0 T, flrw.FutureNullGeodesicAt W0 η r) ∧
      EqOn η γ (Ico 0 T)) : T = 3 / 5 := by
  apply le_antisymm
  · by_contra! h
    exact (lt_irrefl (3 / 5 : ℝ)) (sphere_segment_lt s b (by norm_num) hp hv
      (fun r hr => hγ r ⟨hr.1, hr.2.trans_lt h⟩))
  · by_contra! h
    apply flrw.no_solution_through_of_nonextension W0 hγ hmax
    exact ⟨sphereRay s b, (sphereRay_zero s b).trans hp.symm,
      (sphereRay_velocity s b).trans hv.symm,
      fun _ hr => sphereRay_geodesic s b (hr.2.trans_lt h)⟩

end PseudoRiemannian.Penrose.FLRWWitness
